import DirectedSteiner.Lower.ScaledFlat
import DirectedSteiner.Lower.FlatLine

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {I : Type} [Fintype I] [Fact p.Prime]

private theorem cancel_error {D : ℕ} {θ : I → ZMod p} {μ : (I → Bool) → ZMod p}
    (hμ : Correlates θ d D μ) {S : Finset I} (hS : S.card ≤ d)
    {P : (ZMod p)[X]} (hp : P.natDegree ≤ D) (hv : X^(d+1) ∣ P) :
    (∑ u, μ u * chi S u * linearForm θ u ^ D * P.eval (linearForm θ u)⁻¹) = 0 := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hp),mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  by_cases hkd : k ≤ d
  · simp [X_pow_dvd_iff.mp hv k (Nat.lt_succ_of_le hkd)]
  have hkD := mem_range_succ_iff.mp hk
  calc
    _ = P.coeff k * ∑ u, μ u * chi S u * linearForm θ u ^ (D-k) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      by_cases hz : linearForm θ u = 0
      · simp [hμ.1 u hz]
      rw [pow_sub₀ _ hz hkD,inv_pow]
      ring
    _ = 0 := by rw [hμ.2.2 S hS (D-k) (by omega),mul_zero]

theorem flat_cancel {θ : I → ZMod p} {μ : (I → Bool) → ZMod p}
    (hμ : Correlates θ d (m+2*d) μ) {q : ℕ → (ZMod p)[X]} (hq : Corrections q)
    (c : Fin m → Bool) (β : Fin m → ZMod p) {S : Finset I} (hS : S.card ≤ d) :
    ∑ u, μ u * chi S u * scaled q m d (linearForm θ u)
      (fun i => linearForm θ u * bitVal (c i) + β i) =
    (∏ i, bitVal (c i)) * ∑ u, μ u * chi S u * linearForm θ u ^ (m+2*d) := by
  obtain ⟨hp,hv,he⟩ := flat_line hq m d c β
  have hdeg : (along q m d c β - C (∏ i, bitVal (c i))).natDegree ≤ m+2*d := by
    rw [natDegree_sub_C]
    exact hp
  apply sub_eq_zero.mp
  rw [mul_sum,← sum_sub_distrib]
  apply Eq.trans _ (cancel_error hμ hS hdeg hv)
  refine sum_congr rfl fun u _ => ?_
  by_cases hz : linearForm θ u = 0
  · simp [hμ.1 u hz]
  have hs : (fun i => (linearForm θ u)⁻¹ * (linearForm θ u * bitVal (c i) + β i)) =
      (fun i => bitVal (c i) + (linearForm θ u)⁻¹ * β i) := by
    funext i
    rw [mul_add,← mul_assoc,inv_mul_cancel₀ hz,one_mul]
  rw [scaled,hs,eval_sub,eval_C,he]
  ring

end DirectedSteiner.Fixed.Odd.Construction
