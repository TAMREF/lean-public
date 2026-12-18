import DirectedSteiner.Lower.Circuits

/-! Section 16. Normalized slack for a fixed assignment of distinct
symbols. The routing overhead is constant as the bit string varies. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models
variable {I : Type} [Fintype I] {p d N : ℕ} (S : Blocks I p d)

def slack (Γ Δ : ℝ) (x : Bits I) :=
  (S.count x : ℝ) / p - (2-Δ) / ((p:ℝ)*(Γ-1))

private theorem restriction_average (e : I ↪ Fin N) (f : Bits I → ℝ) :
    (∑ y : Bits (Fin N), f (y ∘ e)) / (Fintype.card (Bits (Fin N)) : ℝ) =
      (∑ z, f z) / (Fintype.card (Bits I) : ℝ) := by
  have shift (z : Bits I) :
      (∑ y : Bits (Fin N), f (y ∘ e + z)) = ∑ y : Bits (Fin N), f (y ∘ e) := by
    refine Fintype.sum_equiv (Equiv.addRight (Function.extend e z 0)) _ _ (fun y => ?_)
    apply congrArg f
    funext i
    change y (e i) + z i = y (e i) + Function.extend e z 0 (e i)
    rw [e.injective.extend_apply]
  have h : (∑ _z : Bits I, ∑ y : Bits (Fin N), f (y ∘ e)) =
      ∑ _y : Bits (Fin N), ∑ z, f z := by
    calc
      _ = ∑ z, ∑ y : Bits (Fin N), f (y ∘ e + z) :=
        sum_congr rfl fun z _ => (shift z).symm
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => Equiv.sum_comp (Equiv.addLeft (y ∘ e)) f
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm (∑ z, f z)]
  exact h

private theorem zero_count :
    (∑ x, S.D x * (S.count x : ℝ)) = 0 := by
  have h (x : Bits I) : (S.count x : ℝ) = ∑ i, ind (S.bad i) x :=
    (sum_boole (fun i => S.bad i x) univ).symm
  simp_rw [h,Finset.mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => S.zero i

theorem correlation (e : I ↪ Fin N) (hp : 0 < p) {Γ Δ : ℝ}
    (hg : 2 ≤ Γ) (h₀ : 0 ≤ Δ) (h₁ : Δ ≤ 1) (hc : ∀ x, 3 ≤ S.count x) :
    (∀ x, 1 / (2 * (p:ℝ)) ≤ S.slack Γ Δ x ∧ S.slack Γ Δ x ≤ 1) ∧
    (∑ y : Bits (Fin N), S.D (y ∘ e) * S.slack Γ Δ (y ∘ e)) /
      (Fintype.card (Bits (Fin N)) : ℝ) ≤ -1 / ((p:ℝ)*(Γ-1)) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hden : (p : ℝ) ≤ p * (Γ-1) := le_mul_of_one_le_right hp'.le (by linarith)
  have hn : 0 ≤ 2-Δ := by linarith
  constructor
  · intro x
    unfold slack
    constructor
    · have hoff : (2-Δ) / ((p:ℝ)*(Γ-1)) ≤ 2/p :=
        (div_le_div_of_nonneg_left hn hp' hden).trans
          (div_le_div_of_nonneg_right (by linarith) hp'.le)
      apply le_sub_iff_add_le.mpr
      refine (add_le_add (one_div_le_one_div_of_le hp' (by linarith)) hoff).trans ?_
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hp'.le
      norm_num
      exact_mod_cast hc x
    · apply (sub_le_self _ (div_nonneg hn (hp'.le.trans hden))).trans
      rw [div_le_iff₀ hp',one_mul]
      exact Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin p))
  · rw [restriction_average e (fun x => S.D x * S.slack Γ Δ x)]
    have expand (x : Bits I) : S.D x * S.slack Γ Δ x =
        S.D x * (S.count x : ℝ) * (p:ℝ)⁻¹ - S.D x * ((2-Δ) / ((p:ℝ)*(Γ-1))) := by
      rw [slack,mul_sub,div_eq_mul_inv,← mul_assoc]
    simp_rw [expand]
    rw [sum_sub_distrib,← sum_mul,← sum_mul,S.zero_count,S.density.norm,zero_mul,
      zero_sub,neg_div,mul_div_cancel_left₀ _ (by positivity),← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (hp'.le.trans hden)

end DirectedSteiner.Lower.Blocks
