import ATSP.Merging
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic

namespace ATSP

noncomputable section

def explicitQ : ℚ := 10261 / 1000
def explicitGamma : ℚ := 239 / 99
def explicitEpsilon : ℚ := 1 / 20000

def explicitParameters : Parameters :=
  ⟨explicitQ, mergingCoefficient explicitGamma explicitEpsilon (3 / 4), 3 / 4⟩

theorem explicit_coefficient :
    explicitParameters.α = 57700398467 / 9899505000 := by
  norm_num [explicitParameters, explicitGamma, explicitEpsilon, mergingCoefficient]

theorem explicit_slack :
    explicitParameters.Δ = 339571843 / 727613617500 := by
  norm_num [Parameters.Δ, Parameters.lambda, explicitParameters, explicitQ, explicitGamma,
    explicitEpsilon, mergingCoefficient]

theorem explicit_threshold :
    (1 : ℝ) / (((explicitGamma : ℝ) - 1) * (3 / 4)) = 33 / 35 := by
  norm_num [explicitGamma]

theorem explicit_valid : explicitParameters.Valid := by
  constructor <;>
    norm_num [explicitParameters, Parameters.c₀, Parameters.lambda, Parameters.Δ,
      explicitQ, explicitGamma, explicitEpsilon, mergingCoefficient]

theorem explicit_ratio : 2 + explicitParameters.q = 12261 / 1000 := by
  norm_num [explicitParameters, explicitQ]

def limitingAlpha : ℝ := 3 + 2 * Real.sqrt 2
def limitingQ : ℝ := 4 + Real.sqrt 2 + Real.sqrt (15 + 6 * Real.sqrt 2)
def limitingRatio : ℝ := 2 + limitingQ

theorem limiting_ratio_formula : limitingRatio = 6 + Real.sqrt 2 + Real.sqrt (15 + 6 * Real.sqrt 2) := by
  unfold limitingRatio limitingQ
  ring

theorem limiting_ratio_lt_explicit : limitingRatio < 12261 / 1000 := by
  have hs : Real.sqrt 2 < 14143 / 10000 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have ht : Real.sqrt (15 + 6 * Real.sqrt 2) < 48466 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  rw [limiting_ratio_formula]
  linarith

/-- The limiting merging coefficient is attained at `1 + √2`. -/
theorem limiting_merging_minimum {γ : ℝ} (hγ : 1 < γ) :
    limitingAlpha ≤ γ + 2 * γ / (γ - 1) := by
  have hden : 0 < γ - 1 := sub_pos.mpr hγ
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : limitingAlpha - γ ≤ 2 * γ / (γ - 1) := by
    rw [le_div_iff₀ hden]
    unfold limitingAlpha
    nlinarith [sq_nonneg (γ - 1 - Real.sqrt 2)]
  linarith

theorem limiting_merging_attained :
    mergingCoefficient (1 + Real.sqrt 2) 0 (3 / 4) = limitingAlpha := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  unfold mergingCoefficient limitingAlpha
  simp only [sub_zero, div_one, add_sub_cancel_left, zero_div, add_zero]
  field_simp [hne]
  nlinarith

theorem limiting_root :
    limitingQ ^ 2 - (limitingAlpha + 5) * limitingQ + limitingAlpha = 0 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt (15 + 6 * Real.sqrt 2)) ^ 2 = 15 + 6 * Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  unfold limitingQ limitingAlpha
  nlinarith

theorem limiting_q_gt_eight : 8 < limitingQ := by
  have hs : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have ht : 4 < Real.sqrt (15 + 6 * Real.sqrt 2) :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  unfold limitingQ
  linarith

theorem limiting_balance :
    limitingQ - limitingAlpha - 4 * (1 + 1 / (limitingQ - 1)) = 0 := by
  have hq : limitingQ - 1 ≠ 0 := by linarith [limiting_q_gt_eight]
  field_simp [hq]
  nlinarith [limiting_root]

/-- Rational parameter choices straddle the limiting ratio with any prescribed slack. -/
theorem rational_parameters_near_limit_above {η : ℝ} (hη : 0 < η) :
    ∃ q γ ε : ℚ, let p : Parameters := ⟨q, mergingCoefficient γ ε (3 / 4), 3 / 4⟩
      1 < (γ : ℝ) ∧ 0 < (ε : ℝ) ∧ (ε : ℝ) < 1 ∧
      1 / (((γ : ℝ) - 1) * (3 / 4)) ≤ 1 ∧ p.Valid ∧ limitingRatio < 2 + p.q ∧ 2 + p.q < limitingRatio + η := by
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show limitingQ < limitingQ + η by linarith)
  let d : ℝ := ((q : ℝ) - limitingQ) / 4
  let g : ℝ := 1 + Real.sqrt 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hs : 4 / 3 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  obtain ⟨γ, hγlo, hγhi⟩ := exists_rat_btwn (show g < g + d by linarith)
  have hγ : 1 < (γ : ℝ) := by dsimp [g] at hγlo; linarith
  have hγd : 0 < (γ : ℝ) + d + 1 := by linarith
  have hemax : 0 < min (1 / 2 : ℝ) (min (3 * d / 4) (d / ((γ : ℝ) + d + 1))) :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos hd hγd))
  obtain ⟨ε, hε, hεhi⟩ := exists_rat_btwn hemax
  have hεhalf := hεhi.trans_le (min_le_left ..)
  have hεd := hεhi.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hεγ := hεhi.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hεone : (ε : ℝ) < 1 := by linarith
  have hγterm : (γ : ℝ) / (1 - (ε : ℝ)) < (γ : ℝ) + d := by
    rw [div_lt_iff₀ (sub_pos.mpr hεone)]
    have hh := (lt_div_iff₀ hγd).mp hεγ
    nlinarith
  have hγterm₂ : 2 * (γ : ℝ) / ((γ : ℝ) - 1) ≤ 2 + Real.sqrt 2 := by
    rw [div_le_iff₀ (sub_pos.mpr hγ)]
    dsimp [g] at hγlo
    have hh := mul_le_mul_of_nonneg_left (show Real.sqrt 2 ≤ (γ : ℝ) - 1 by linarith)
      (Real.sqrt_nonneg 2)
    have hs₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hα : mergingCoefficient γ ε (3 / 4) < limitingAlpha + 3 * d := by
    unfold mergingCoefficient limitingAlpha
    dsimp [g] at hγhi
    linarith
  have hq : 8 < (q : ℝ) := limiting_q_gt_eight.trans hqlo
  have hq₁ : 1 < (q : ℝ) := by linarith
  let p : Parameters := ⟨q, mergingCoefficient γ ε (3 / 4), 3 / 4⟩
  have hlambda : p.lambda ≤ 1 / (limitingQ - 1) :=
    one_div_le_one_div_of_le (by linarith [limiting_q_gt_eight]) (by linarith)
  have hthreshold : (1 : ℝ) / (((γ : ℝ) - 1) * (3 / 4)) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos (sub_pos.mpr hγ) (by norm_num))]
    dsimp [g] at hγlo
    linarith
  refine ⟨q, γ, ε, hγ, hε, hεone, hthreshold, ?_, ?_, ?_⟩
  · change p.Valid
    constructor
    · exact hq₁
    · change 0 ≤ mergingCoefficient γ ε (3 / 4)
      unfold mergingCoefficient
      positivity
    · norm_num [p]
    · change (3 / 4 : ℝ) ≤ 1 - 2 / (q : ℝ)
      have hh : (2 : ℝ) / (q : ℝ) ≤ 1 / 4 := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith
    · change (1 : ℝ) / ((q : ℝ) - 1) ≤ 1
      rw [div_le_iff₀ (sub_pos.mpr hq₁)]
      linarith
    · change 0 ≤ (q : ℝ) - mergingCoefficient γ ε (3 / 4) - 4 * (1 + p.lambda)
      dsimp [d] at hα
      linarith [limiting_balance]
  · change 2 + limitingQ < 2 + (q : ℝ)
    linarith
  · change 2 + (q : ℝ) < 2 + limitingQ + η
    linarith

/-- Rational parameter choices give every additive slack above the limiting ratio. -/
theorem rational_parameters_near_limit {η : ℝ} (hη : 0 < η) :
    ∃ q γ ε : ℚ, let p : Parameters := ⟨q, mergingCoefficient γ ε (3 / 4), 3 / 4⟩
      1 < (γ : ℝ) ∧ 0 < (ε : ℝ) ∧ (ε : ℝ) < 1 ∧
      1 / (((γ : ℝ) - 1) * (3 / 4)) ≤ 1 ∧ p.Valid ∧ 2 + p.q < limitingRatio + η := by
  obtain ⟨q, γ, ε, hγ, hε, hε', hthreshold, hp, _, hratio⟩ :=
    rational_parameters_near_limit_above hη
  exact ⟨q, γ, ε, hγ, hε, hε', hthreshold, hp, hratio⟩

end
end ATSP
