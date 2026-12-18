import DirectedSteiner.Models.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Section 15. Positivity for a signed matrix whose nonzero entries are
transitive and multiplicative. Each connected component contributes one
square, including components with only one element. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity

variable {V : Type} [Fintype V]

theorem signed_kernel (a : V → V → ℝ) (diag : ∀ i, a i i = 1)
    (symm : ∀ i j, a i j = a j i)
    (step : ∀ i j k, a i j ≠ 0 → a j k ≠ 0 → a i k = a i j * a j k)
    (c : V → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * a i j := by
  generalize (univ : Finset V) = s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain rfl | ⟨x,hx⟩ := s.eq_empty_or_nonempty
    · simp
    let linked := fun i => a x i ≠ 0
    have propagate {i j} (hi : linked i) (hij : a i j ≠ 0) : linked j := by
      unfold linked
      rw [step x i j hi hij]
      exact mul_ne_zero hi hij
    let U := s.filter linked
    let R := s.filter fun i => ¬ linked i
    have hr : R ⊂ s := by
      refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x,hx,?_⟩
      exact fun h => (mem_filter.mp h).2 (by simp [linked,diag])
    rw [← sum_filter_add_sum_filter_not s linked]
    apply add_nonneg
    · refine (sq_nonneg (∑ i ∈ U, c i * a x i)).trans_eq ?_
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hxi : linked i := (mem_filter.mp hi).2
      have hix : a i x ≠ 0 := by rw [symm]; exact hxi
      calc
        _ = ∑ j ∈ U, c i * c j * a i j := by
          refine sum_congr rfl fun j hj => ?_
          rw [step i x j hix (mem_filter.mp hj).2, symm i x]
          ring
        _ = _ := by
          refine sum_subset (filter_subset _ _) fun j hj hn => ?_
          have hz : a i j = 0 := by
            by_contra hij
            exact hn (mem_filter.mpr ⟨hj,propagate hxi hij⟩)
          rw [hz, mul_zero]
    · refine (ih R hr).trans_eq (sum_congr rfl fun i hi => ?_)
      refine sum_subset (filter_subset _ _) fun j hj hn => ?_
      have hz : a i j = 0 := by
        by_contra hij
        apply hn
        exact mem_filter.mpr ⟨hj,fun hj' => (mem_filter.mp hi).2
          (propagate hj' (by rw [symm]; exact hij))⟩
      rw [hz, mul_zero]

end DirectedSteiner.Models.Parity
