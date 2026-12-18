import GroupSteiner.CompressedTour.Allocate

/-! Pad at the root and identify the endpoints of the finite schedule.
All subsequent shifts use the same periodic line. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V G : Type} {X : Space V} {C : Layout} {r : V} {m M : ℕ} {y : Line V}
    {f : V → Finset G} {a : Finset G}

structure Circuit (X : Space V) (C : Layout) (r : V) (y : Line V) : Prop where
  periodic : ∀ i, y (i+C.M) = y i
  fair : ∀ i, Fair X (y i) (y (i+1))
  cost : travel X y 0 C.M ≤ (C.M:ℝ)/16
  near : ∀ i, X.dist r (y i).1 ≤ (C.M:ℝ)/16

def tile (y : Line V) (M : ℕ) : Line V := fun i => y (i%M)

theorem tile_eq (h : Segment X r r y M) {i : ℕ} (hi : i ≤ M) :
    tile y M i = y i := by
  rcases eq_or_lt_of_le hi with rfl|hi
  · simp [tile,h.stop,h.start]
  · rw [tile,Nat.mod_eq_of_lt hi]

theorem tile_step (h : Segment X r r y M) (hm : 0 < M) (i : ℕ) :
    tile y M (i+1) = y (i%M+1) := by
  rw [tile,← Nat.mod_add_mod i M]
  exact tile_eq h (Nat.mod_lt _ hm)

theorem tile_service (f : V → Finset G) (M : ℕ) (a : Finset G) (y : Line V) :
    tally f a (tile y M) M = tally f a y M := by
  apply sum_congr rfl
  intro i hi
  rw [tile,Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem circuit_of_segment (h : Segment X r r y C.M) (hc : travel X y 0 C.M ≤ (C.M:ℝ)/16) :
    Circuit X C r (tile y C.M) := by
  refine ⟨fun i => by simp [tile],?_,?_,?_⟩
  · intro i
    rw [tile_step h C.M_pos i]
    exact h.fair _ (Nat.mod_lt _ C.M_pos)
  · apply le_trans _ hc
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [jump,zero_add,tile_eq h this.le,tile_eq h this,jump]
  · intro i
    have hd := (travel_dist X y 0 (i%C.M)).trans ((travel_mono X y 0
      (Nat.mod_lt _ C.M_pos).le).trans hc)
    rw [h.start,zero_add] at hd
    exact hd

theorem schedule [DecidableEq G] (hn₀ : 0 < C.n) (z : Route V r r) (hc : z.cost X ≤ (C.M:ℝ)/16)
    (hz : z.count ≤ 2*C.n+1) (ha : a ⊆ z.report f) (hn : a.Nonempty) :
    ∃ y : Line V, Circuit X C r y ∧ Service f C.M a.card a y C.M := by
  have hk := card_pos.mpr hn
  obtain ⟨m,y,hy,ht,hb,hs⟩ := allocate X f C.M hk z ha
  have hshare : share C.M a.card a = (C.M:ℝ)/2 := by
    unfold share
    have h₀ : 0 < (a.card:ℝ) := by exact_mod_cast hk
    field_simp
  have hm : m ≤ C.M := by
    have hs' : 32*(C.n:ℝ) ≤ C.M := by exact_mod_cast C.size
    have hm' : (0:ℝ) < C.M := by exact_mod_cast C.M_pos
    have hp : 1 ≤ C.n := hn₀
    have ht' : (z.count:ℝ) ≤ 2*C.n+1 := by exact_mod_cast hz
    have hp' : (1:ℝ) ≤ C.n := by exact_mod_cast hp
    rw [hshare] at hb
    exact_mod_cast (show (m:ℝ) ≤ C.M by linarith)
  let p := pause r
  have hw := pause_ok X r (C.M-m)
  have he := hy.stop.trans hw.start.symm
  let x := splice y p m
  have hx : Segment X r r x C.M := by
    have ht' := hy.join hw
    rw [Nat.add_sub_of_le hm] at ht'
    exact ht'
  have hc' : travel X x 0 C.M ≤ (C.M:ℝ)/16 := by
    have hp := travel_splice X he (C.M-m)
    rw [Nat.add_sub_of_le hm,pause_cost] at hp
    exact hp.trans_le (by rw [add_zero]; exact ht.trans hc)
  refine ⟨_,circuit_of_segment hx hc',?_⟩
  intro c hsub
  rw [tile_service]
  have ht' := tally_splice f c he (C.M-m)
  rw [Nat.add_sub_of_le hm] at ht'
  exact (hs _ hsub).trans (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans_eq ht'.symm))

end GroupSteiner.Tour
