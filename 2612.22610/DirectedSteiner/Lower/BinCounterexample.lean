import DirectedSteiner.Lower.PrizeScaling

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

theorem negative_bin :
    ∃ (S : Finset Unit) (p : Unit → ℝ) (f : Unit → ℕ) (N : ℕ),
      S.Nonempty ∧ (∀ t ∈ S, f t < N) ∧
      ¬ ∃ i < N, let U := S.filter fun t => f t = i
                 U.Nonempty ∧ gain p S ≤ N * gain p U := by
  refine ⟨{()},fun _ => -1,fun _ => 0,2,by simp,by simp,?_⟩
  rintro ⟨i,hi,hu,hg⟩
  have hz : i = 0 := (mem_filter.mp hu.choose_spec).2.symm
  subst i
  norm_num [gain] at hg

end DirectedSteiner.Rounding.Prize
