import DirectedSteiner.Endpoint.Embed
import DirectedSteiner.Endpoint.Depth

/-! The single endpoint relaxation. Every feasible tree occurs at its exact projected cost. The deterministic extraction only depends on the fractional point and the arc prices. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type} [Fintype V] {G : Net V} {s : ℕ} {x : Vector V} {p : Point V}

def system (G : Net V) (s : ℕ) := grammar s (groups G.terminals.card s) G.root ∅

structure LP (G : Net V) (s : ℕ) (x : Vector V) (p : Point V) : Prop where
  base : G.Base x
  valid : (system G s).Valid G p
  unit : (p []).cap = 1
  full : ∀ t ∈ G.terminals, (p []).mass t = 1
  charge : ∀ e ∈ G.arcs, (p []).flow e ≤ x e

theorem nodes (hk : 0 < G.terminals.card) (hs : 0 < s) (hu : s ≤ depth G.terminals.card) :
    (system G s).size + 1 ≤
      (Fintype.card V+1)^(48*2^s*groups G.terminals.card s) := by
  unfold system
  apply le_trans _ (volume_bound hk (card_le_univ _) hs)
  apply grammar_size
  simpa using blocks_le hu

theorem represents {A : Arcs V} (ha : G.Feasible A) (ht : G.terminals.Nonempty) (hs : 0 < s) :
    ∃ p, LP G s (incidence A) p ∧ ∀ c : Cost V, c.value (incidence A) G.arcs = c.bill A := by
  obtain ⟨t,hp,hr,hy,hl,he⟩ := Canopy.compress ha ht
  have hc : (Piece.packed t).Clean G := by
    constructor
    · intro v; rw [Piece.packed_count hp]; split <;> omega
    · intro e hn
      rw [Piece.packed_load]
      have hh := hl e
      rw [ite_eq_right (show e ∉ A from fun h => hn (ha.1 h))] at hh
      omega
  have hd : (Piece.packed t).small (s*groups G.terminals.card s) := by
    rw [Piece.small,Piece.packed_size]
    exact (Nat.mul_le_mul_right _ (by omega : t.legs.length ≤ 2*G.terminals.card)).trans
      ((depth_test (card_pos.mpr ht)).mp (blocks hs))
  have hm := covers G s (groups G.terminals.card s) _ G.root ∅ hc (hr ▸ Piece.packed_fits hp)
    (empty_subset _) hd
  obtain ⟨p,hv,hc',hm',hf⟩ := hm
  refine ⟨p,⟨Net.base_of_tree ha,hv,hc',?_,?_⟩,fun c => G.objective c ha.1⟩
  · intro v h
    rw [hm',Piece.packed_count hp,hy,ite_eq_left h,Nat.cast_one]
  · intro e _
    apply (hf e).trans
    rw [Piece.packed_load,incidence]
    have hh := hl e
    split <;> rename_i hx
    · rw [ite_eq_left hx] at hh; exact_mod_cast hh
    · rw [ite_eq_right hx] at hh; exact_mod_cast hh

def trial (G : Net V) (c : Cost V) (s : ℕ) (p : Point V) :=
  (system G s).draw G c p

def extract (G : Net V) (c : Cost V) (s : ℕ) (p : Point V) :=
  rounded G c (groups G.terminals.card s+1) (fun _ => trial G c s p) (batches G.terminals.card)

theorem LP.regular (h : LP G s x p) (c : Cost V) :
    Regular G c (↑(groups G.terminals.card s+1 : ℕ)) (trial G c s p) := by
  have hc := correct G s (groups G.terminals.card s) G.root ∅
  have he := hc.score c p h.valid
  rw [h.unit] at he
  rw [Nat.cast_succ]
  exact he.regular ((system G s).positive G c p)
    (hc.links c p h.valid (h.unit.symm ▸ one_pos)) h.full

theorem LP.price (h : LP G s x p) (c : Cost V) (q : ℝ) :
    expected G.terminals q (trial G c s p) ≤ c.value x G.arcs := by
  have he := System.pays h.valid c q
  rw [h.unit,one_mul] at he
  exact he.trans (sum_le_sum (fun e he' =>
    mul_le_mul_of_nonneg_left (h.charge e he') (c.pos e)))

/-- Theorem 12.4. A single LP and at most one unit of second moment per joint level. -/
theorem endupper (h : LP G s x p) (c : Cost V) :
    G.Tree (extract G c s p) ∧
    c.bill (extract G c s p) ≤
      (((groups G.terminals.card s:ℝ)+1)*batches G.terminals.card+1) * c.value x G.arcs := by
  obtain ⟨ht,hb⟩ := rounding (f:=fun _ => trial G c s p)
    (Nat.succ_pos (groups G.terminals.card s)) (fun _ _ => h.regular c)
    h.base.feasible (batches_cover _) (h.base.objective c) (fun _ ht => h.base.shortcut c ht)
  refine ⟨ht,hb.trans ?_⟩
  rw [add_mul _ 1 (c.value x G.arcs),one_mul,mul_assoc,Nat.cast_succ]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := sum_le_sum (s:=range (batches G.terminals.card)) (fun i _ => h.price c (discount i))
  rw [sum_const,card_range,nsmul_eq_mul] at he
  exact he

end DirectedSteiner.Rounding.Endpoint
