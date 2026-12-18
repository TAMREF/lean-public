import GroupSteiner.CompressedTour.Splice

/-! Allocate consecutive slots to links of a comparison walk. A zero
link also receives one slot. This permits the doubled traversal itself,
without a first-visit shortcut. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V G : Type} {X : Space V} {M k m n : ℕ} {u v w : V} {a b : Finset G}
    {f : V → Finset G}

def pause (u : V) : Line V := fun _ => (u,0)

def ride (u v : V) (n : ℕ) : Line V := fun i => if i < n then (u,i) else (v,0)

theorem pause_ok (X : Space V) (u : V) (m : ℕ) : Segment X u u (pause u) m :=
  ⟨rfl,rfl,by simp [Fair,pause,X.self]⟩

theorem pause_cost (X : Space V) (u : V) (m : ℕ) : travel X (pause u) 0 m = 0 := by
  simp [travel,jump,pause,X.self]

theorem ride_ok (hn : 0 < n) (hd : X.dist u v ≤ n) : Segment X u v (ride u v n) n := by
  refine ⟨ite_eq_left hn,ite_eq_right (by omega),?_⟩
  intro i hi
  rw [ride,ite_eq_left hi,ride]
  split
  · simp [Fair,X.self]
  · have he : n = i+1 := by omega
    subst n
    simpa [Fair] using hd

theorem ride_cost (X : Space V) (u v : V) (hn : 0 < n) :
    travel X (ride u v n) 0 n = X.dist u v := by
  cases n with
  | zero => omega
  | succ n =>
    unfold travel
    rw [sum_range_succ]
    have he : ∑ i ∈ range n, jump X (ride u v (n+1)) (0+i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      simp [jump,ride,show i < n+1 by omega,this,X.self]
    rw [he,zero_add]
    simp [jump,ride]

def share (M k : ℕ) (a : Finset G) := (M:ℝ)*a.card / (2*k)

theorem share_nonneg (M k : ℕ) (a : Finset G) : 0 ≤ share M k a := by
  unfold share
  positivity

theorem pause_service (hk : 0 < k) (ha : a ⊆ f u) (hm : share M k a ≤ m) :
    Service f M k a (pause u) m := by
  intro c hc
  by_cases h : c.Nonempty
  · obtain ⟨i,hi⟩ := h
    have he : tally f c (pause u) m = m := by
      simp [tally,serves,pause,show ∃ j ∈ c, j ∈ f u from ⟨i,hi,ha (hc hi)⟩]
    rw [he]
    apply (Nat.mul_le_mul_left M (card_le_card hc)).trans
    rw [share,div_le_iff₀ (by positivity),mul_comm (m:ℝ)] at hm
    exact_mod_cast hm
  · simp [not_nonempty_iff_eq_empty.mp h]

variable [DecidableEq G]
def Timed (X : Space V) (f : V → Finset G) (M k : ℕ) (z : Route V u v) (a : Finset G) :=
  ∃ (m : ℕ) (y : Line V), Segment X u v y m ∧ travel X y 0 m ≤ z.cost X ∧
    (m:ℝ) ≤ z.cost X + 2*z.count + share M k a ∧ Service f M k a y m

omit [DecidableEq G] in
theorem timed_link (X : Space V) (v : V) (hk : 0 < k) (ha : a ⊆ f u) :
    Timed X f M k (.link u v) a := by
  let m := ⌈share M k a⌉₊
  let n := max 1 ⌈X.dist u v⌉₊
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) (le_max_left ..)
  have hd : X.dist u v ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈X.dist u v⌉₊)
  have hp := pause_ok X u m
  have hr := ride_ok hn hd
  have he := hp.stop.trans hr.start.symm
  refine ⟨m+n,_,hp.join hr,?_,?_,?_⟩
  · rw [travel_splice X he,pause_cost,ride_cost X _ _ hn,zero_add]
    exact le_rfl
  · have hm : (m:ℝ) < share M k a + 1 := Nat.ceil_lt_add_one (share_nonneg ..)
    have hh : (n:ℝ) ≤ X.dist u v + 1 := by
      unfold n
      rw [Nat.cast_max,Nat.cast_one]
      exact max_le (by linarith [X.nonneg u v]) (Nat.ceil_lt_add_one (X.nonneg _ _)).le
    rw [Route.cost,Route.count,Nat.cast_add,Nat.cast_one]
    linarith only [hm,hh]
  · intro c hc
    rw [tally_splice f c he]
    exact (pause_service hk ha (Nat.le_ceil _) c hc).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

theorem allocate (X : Space V) (f : V → Finset G) (M : ℕ) (hk : 0 < k)
    (z : Route V u v) (ha : a ⊆ z.report f) : Timed X f M k z a := by
  induction z generalizing a with
  | link => exact timed_link X _ hk ha
  | @join u v w p q ih ik =>
    have hb : a \ p.report f ⊆ q.report f := fun i hi =>
      (mem_union.mp (ha (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
    obtain ⟨m,x,hx,ht,hc,hs⟩ := ih (a:=a ∩ p.report f) inter_subset_right
    obtain ⟨n,y,hy,ht',hc',hs'⟩ := ik hb
    have he := hx.stop.trans hy.start.symm
    refine ⟨m+n,_,hx.join hy,?_,?_,?_⟩
    · rw [travel_splice X he,Route.cost]
      exact add_le_add ht ht'
    · have hsum : share M k (a ∩ p.report f) + share M k (a \ p.report f) =
          share M k a := by
        unfold share
        rw [← add_div,← mul_add,← Nat.cast_add,add_comm (a ∩ _).card,card_sdiff_add_card_inter]
      rw [Route.cost,Route.count,Nat.cast_add,Nat.cast_add]
      linarith only [hc,hc',hsum]
    · have hsrv := hs.join hs' he
      rwa [show a ∩ p.report f ∪ a \ p.report f = a by ext; simp] at hsrv

end GroupSteiner.Tour
