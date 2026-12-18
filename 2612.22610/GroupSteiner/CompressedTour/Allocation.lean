import GroupSteiner.CompressedTour.Endpoints

/-! Direct feasibility and the price bound for the sum of the child
allocations and the two rounded outside links. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V : Type} {X : Space V} {C : Layout} {y : Line V} {u v : V} {d t : ℕ}

def gross (X : Space V) (C : Layout) (d : ℕ) (u v : V) (z : ℕ → V) (a : ℕ → ℕ) :=
  C.up d (X.dist u (z 0)) + (∑ i ∈ range C.P.q, a i) + C.up d (X.dist (z C.P.q) v)

theorem chain_distance {z : ℕ → V} {a : ℕ → ℕ} (n : ℕ)
    (hp : ∀ i < n, X.dist (z i) (z (i+1)) ≤ (a i:ℝ)*C.unit d) :
    X.dist (z 0) (z n) ≤ ((∑ i ∈ range n, a i : ℕ):ℝ)*C.unit d := by
  induction n with
  | zero => simp [X.self]
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,add_mul]
    exact (X.tri _ _ _).trans (add_le_add (ih (fun i hi => hp i (by omega)))
      (hp n (by omega)))

theorem gross_fits {z : ℕ → V} {a : ℕ → ℕ}
    (hp : ∀ i < C.P.q, X.dist (z i) (z (i+1)) ≤ (a i:ℝ)*C.unit d) :
    X.dist u v ≤ (gross X C d u v z a:ℝ)*C.unit d := by
  rw [gross,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact (X.tri u (z C.P.q) v).trans (add_le_add
    ((X.tri u (z 0) (z C.P.q)).trans (add_le_add (C.up_ge ..) (chain_distance _ hp))) (C.up_ge ..))

theorem outside_cost {a b z : V} (hz : X.dist z b ≤ C.rho d) :
    (C.up d (X.dist a z):ℝ) * C.unit d ≤ X.dist a b + C.rho d + C.unit d := by
  apply (C.up_le d (X.nonneg _ _)).trans
  rw [X.symm] at hz
  exact add_le_add ((X.tri a b z).trans (add_le_add le_rfl hz)) le_rfl

variable [Fintype V]

theorem children_cost {a : ℕ → ℕ}
    (hb : ∀ i, (a i:ℝ)*C.unit d ≤ ceilingCost X C y d (t+i*C.span d)
        (boundary X C y d t i) (boundary X C y d t (i+1))) :
    ((∑ i ∈ range C.P.q, a i:ℕ):ℝ)*C.unit d ≤ travel X y t (C.span (d+1)) +
      C.P.q * (C.overhead d + 2*C.rho d) := by
  rw [Nat.cast_sum,sum_mul,C.span_succ,← travel_chunks]
  apply le_trans (b:=∑ i ∈ range C.P.q,
    (travel X y (t+i*C.span d) (C.span d) + (C.overhead d + 2*C.rho d)))
  · apply sum_le_sum
    intro i _
    apply (hb i).trans
    unfold ceilingCost
    linarith only [displaced X C y d t i,displaced_next X C y d t i]
  · rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]

theorem gross_bound {a : ℕ → ℕ}
    (hb : ∀ i, (a i:ℝ)*C.unit d ≤ ceilingCost X C y d (t+i*C.span d)
        (boundary X C y d t i) (boundary X C y d t (i+1))) :
    (gross X C d u v (boundary X C y d t) a:ℝ) * C.unit d + C.unit (d+1) ≤
      ceilingCost X C y (d+1) t u v := by
  have h₁ := outside_cost (a:=u) (displaced X C y d t 0)
  have h₂ := outside_cost (a:=v) (displaced X C y d t C.P.q)
  rw [zero_mul,add_zero] at h₁
  rw [X.symm v (boundary X C y d t C.P.q),← C.span_succ] at h₂
  rw [gross,Nat.cast_add,Nat.cast_add,add_mul,add_mul,ceilingCost]
  linarith only [h₁,h₂,children_cost hb,C.overhead_step d]

end GroupSteiner.Tour
