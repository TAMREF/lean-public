import DirectedSteiner.Tradeoff.Balance

/-! The gain absorbs the polynomial factor in log n, including when
the main ratio exponent is zero. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open SAT Filter
namespace Target
variable {P : Target} {s : ℕ}

variable {C : ℝ}

theorem small_power (P : Target) (C : ℝ) :
    ∀ᶠ s : ℕ in atTop, 4*(C*(1210:ℝ)^P.γ)*(slack s:ℝ)^P.γ ≤ slack s := by
  have he := (tendsto_rpow_atTop (sub_pos.mpr P.gamma_lt)).comp slack_top
  filter_upwards [he.eventually (eventually_ge_atTop (4*(C*(1210:ℝ)^P.γ))),
    eventually_gt_atTop (0:ℕ)] with s hx hs
  have hp := slack_pos hs
  change 4*(C*(1210:ℝ)^P.γ) ≤ (slack s:ℝ)^(1-P.γ) at hx
  apply (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (slack s:ℝ)^P.γ)).trans_eq
  rw [← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]

theorem small_log (C : ℝ) (hc : 0 < C) :
    ∀ᶠ s : ℕ in atTop, 4*C*(11+lg s) ≤ slack s := by
  filter_upwards [base_top.eventually (eventually_ge_atTop (8*C)),
    eventually_gt_atTop (0:ℕ)] with s hx hs
  have hp : (256:ℝ) ≤ overhead s := by exact_mod_cast base_large hs
  have he : 11+lg s ≤ 2*(overhead s:ℝ) := by linarith [log_le hs]
  rw [slack,Nat.cast_pow,sq]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*C)).trans
  rw [show 4*C*(2*(overhead s:ℝ)) = 8*C*overhead s by ring]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

theorem ratio_bound (v : P.Valid s) (hc : 0 < C)
    (hx : 4*(C*(1210:ℝ)^P.γ)*(slack s:ℝ)^P.γ ≤ slack s)
    {n : ℕ} (hn : 4*s ≤ n) (hl : lg n ≤ v.pair.timeExponent) :
    4*C*(lg n)^P.γ ≤ P.gain s := by
  have hs := v.positive
  have hb := P.space_ge hs
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (zero_le_one.trans (v.low hn)) (hl.trans v.sizes) P.ratio)
      (by positivity : (0:ℝ) ≤ 4*C)).trans
  rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ P.space s),space,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity)]
  exact (show 4*C*((1210:ℝ)^P.γ*((s:ℝ)^(P.p*P.γ)*(slack s:ℝ)^P.γ)) =
    (s:ℝ)^(P.p*P.γ)*(4*(C*(1210:ℝ)^P.γ)*(slack s:ℝ)^P.γ) by ring).trans_le
      (mul_le_mul_of_nonneg_left hx (by positivity))

theorem gap (v : P.Valid s) (hc : 0 < C)
    (hx : 4*(C*(1210:ℝ)^P.γ)*(slack s:ℝ)^P.γ ≤ slack s)
    (he : 4*C*(11+lg s) ≤ slack s)
    {n : ℕ} (hn : 4*s ≤ n) (hl : lg n ≤ v.pair.timeExponent) :
    lg (3*((v.pair.h:ℝ)+1)) + C*((lg n)^P.γ+lg (lg n)) < v.pair.u := by
  have ha := height_small v.positive v.pair.size
  have hm := mul_le_mul_of_nonneg_left (v.log_size hn hl) (show 0 ≤ 4*C by positivity)
  have hu : P.gain s ≤ v.pair.u := Nat.le_ceil _
  linarith only [ha,hm,hu,he,ratio_bound v hc hx hn hl,P.gain_ge v.positive]

end Target
end DirectedSteiner.Tradeoff
