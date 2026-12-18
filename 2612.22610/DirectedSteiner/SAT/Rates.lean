import DirectedSteiner.SAT.Game

/-! Normalize by the actual number of terminals, keeping the sharper
sum of errors in the recovery threshold. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


def loss (D Q U : ℕ) := honestRate D Q U + falseRate D Q U

theorem rate_compare {D Q U : ℕ} (hd : 0 < D) (hq : 0 < Q) :
    falseRate D Q U ≤ honestRate D Q U := by
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  calc
    _ ≤ 1/(Q:ℝ)^U := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hq' ((Nat.le_mul_of_pos_left _ hd).trans (by omega)))
    _ = (1/(Q:ℝ))^U := by rw [div_pow,one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hd' (by positivity)) U

theorem cost_rate {D Q U : ℕ} (hd : 0 < D) (hq : 0 < Q) (hh : (D:ℝ)/Q ≤ 1/2) :
    0 < loss D Q U ∧ loss D Q U ≤ 2*honestRate D Q U ∧
    2*honestRate D Q U ≤ 2 / (2:ℝ)^U := by
  refine ⟨by unfold loss honestRate falseRate; positivity,?_,?_⟩
  · rw [loss,two_mul]; exact add_le_add le_rfl (rate_compare hd hq)
  · rw [honestRate,div_eq_mul_one_div (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hh U).trans_eq (by rw [div_pow,one_pow])) (by norm_num)

theorem floor_rate {D Q k U : ℕ} (hd : 0 < D) (hq : 0 < Q) (hk : Q^U ≤ k) :
    1 / (k:ℝ) ≤ honestRate D Q U := by
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  calc
    _ ≤ 1/(Q:ℝ)^U := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk)
    _ = (1/(Q:ℝ))^U := by rw [div_pow,one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hd' (by positivity)) U

theorem threshold {h D d U : ℕ} {K W : Type} [Nonempty K] [Fintype K] [Fintype W]
    (hd : 0 < d) (hD : 0 < D) (hw : 0 < Fintype.card W) :
    Protocol.threshold h W (Test K d U) (honestRate D (Fintype.card K) U)
      (falseRate D (Fintype.card K) U) = loss D (Fintype.card K) U := by
  apply max_eq_right
  apply le_add_of_le_of_nonneg _ (by unfold falseRate; positivity)
  apply floor_rate hD Fintype.card_pos
  rw [Protocol.count_terminals,tests]
  exact (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_mul_of_pos_left _ hd)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hw h))

end DirectedSteiner.SAT
