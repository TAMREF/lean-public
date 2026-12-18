import DirectedSteiner.Lower.EnvelopeOne

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Decoding.Fast

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

theorem envsize_zero :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ k S : ℕ, 2 ≤ k → k ≤ n →
      ∀ ρ : ℝ, 1 ≤ ρ → (SufficesAt n k S ρ ∨ DiscountsAt n k S ρ ∨ AvailabilityAt n k S ρ) →
        lg n * lg k / two (A * SAT.shape (lg (4 * lg n))) ≤ lg (max n S) * lg (2*ρ) := by
  obtain ⟨A,hA,lower⟩ := envsize_one
  have ht : Tendsto (fun n : ℕ => lg (4*lg n)) atTop atTop := by
    have hlog := Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
    exact hlog.comp ((hlog.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 4))
  refine ⟨A,hA,?_⟩
  filter_upwards [lower,ht.eventually (eventually_ge_atTop (2:ℝ)),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=3)).bound
      (by norm_num : (0:ℝ) < 1))] with n h ht' hc k S hk hkn ρ hr H
  apply le_trans _ (h k S hk hkn ρ hr H)
  have hm := Encoding.log_one (by exact_mod_cast hk : (2:ℝ) ≤ k)
  have hn := Encoding.log_one (by exact_mod_cast hk.trans hkn : (2:ℝ) ≤ n)
  apply div_le_div_of_nonneg_left (by positivity) (two_pos _)
  apply two_mono.monotone
  apply mul_le_mul_of_nonneg_left _ hA.le
  let x := lg (4*lg n)
  have hx : 2 ≤ x := ht'
  have hy : 1 ≤ lg x := Encoding.log_one hx
  have hxy : lg x ≤ x^((2:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [SAT.shape_cube (by linarith)]
    change ‖(lg x)^3‖ ≤ 1 * ‖x‖ at hc
    rw [Real.norm_of_nonneg (by positivity),one_mul,Real.norm_of_nonneg (by positivity)] at hc
    exact hc.trans (by nlinarith)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hxy (by linarith)

end DirectedSteiner.Lower
