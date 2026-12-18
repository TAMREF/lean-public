import DirectedSteiner.Lower.PortRank

/-! Uniformity of the two-price bound. The same graph works for every
price in an interval, including the smallest admissible price. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models

variable {I n E : Type} [Fintype I] [Fintype n] [AddCommGroup E] [Module ℝ E]
    {p d N : ℕ} (S : Blocks I p d) {Z F C B : Type}
    [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m Γ ρ : ℝ}

set_option maxHeartbeats 2000000

theorem price_range (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hc : ∀ x, 3 ≤ S.count x)
    (hN : Fintype.card I * (max 65536 ⌈2 * (p:ℝ) * (Γ-1) * 2^Fintype.card I⌉₊)^8 ≤ N)
    (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y : Bits (Fin N), Few P (S.negative (fun _ => y)) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C))
    (hΓ : 2 ≤ Γ) (hm : 0 ≤ m) (hr : 0 < ρ)
    (hgap : ρ*Γ*(p+2) ≤ Γ*m / (1 + 3*Γ*m/J))
    {γ : ℝ} (hl : 2 ≤ γ) (hu' : γ ≤ Γ)
    (Y : HasFormulation P.unitGraph γ (ρ*γ) n E) :
    N^d ≤ (Fintype.card n + 1)^20 := by
  have hΓ₀ : 0 < Γ := by linarith
  have hγ : 0 < γ := by linarith
  refine port_lower S hd hu hc ?_ H hw htp few hJ hk hl hm (mul_pos hr hγ) ?_ Y
  · apply le_trans _ hN
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    apply max_le_max le_rfl
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu' 1) (by positivity)) (by positivity)
  · rw [mul_comm ρ Γ,mul_assoc Γ,mul_div_assoc] at hgap
    rw [mul_comm ρ γ,mul_assoc γ,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hγ.le
    apply (le_of_mul_le_mul_left hgap hΓ₀).trans
    exact div_le_div_of_nonneg_left hm (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu' (by norm_num)) hm) hJ.le) _)

end DirectedSteiner.Lower.Blocks
