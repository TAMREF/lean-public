import DirectedSteiner.Lower.PrizeSimplex

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {V : Type} [Fintype V] (M : Market V) (p : V → ℝ)

private theorem income_sum (y z : Arm V → ℝ) :
    ∑ i ∈ arms M p, z i * gradient M p y i =
    M.income (shares p y) (shares p z) := by
  rw [arms,Finset.sum_sigma,Finset.sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : 1 ≤ p t
  · rw [ite_eq_left ht]
    exact sum_congr rfl fun o _ => by
      simp only [shares,gradient,ite_eq_left ht]
      ring
  · rw [ite_eq_right ht]
    simp [shares,ht]

theorem loss_bound (hm : M.Limits) (y : Arm V → ℝ) (i : Arm V) (hi : i ∈ arms M p) :
    0 ≤ gradient M p y i ∧ gradient M p y i ≤ 1 := by
  obtain ⟨ht,ho⟩ := Finset.mem_sigma.mp hi
  have hp := (mem_filter.mp ht).2
  have h := hm.loss_bound (shares p y) ho
  exact ⟨div_nonneg h.1 (zero_le_one.trans hp),
    (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr (by rw [one_mul]; exact h.2.trans hp)⟩

theorem subgradient (hm : M.Limits) (y z : Arm V → ℝ) :
    M.norm * (∑ i ∈ arms M p, z i * gradient M p y i) ≤ objective M p z ∧
    M.norm * (∑ i ∈ arms M p, y i * gradient M p y i) = objective M p y := by
  rw [income_sum,income_sum]
  exact ⟨M.compare hm _ _,M.exact_loss hm _⟩

end DirectedSteiner.Rounding.Prize
