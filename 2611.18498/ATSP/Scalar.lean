import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar estimate used to pay for completing a missed laminar child. -/

noncomputable section


namespace ATSP

structure Parameters where
  q : ℝ
  α : ℝ
  θ : ℝ

namespace Parameters

def lambda (p : Parameters) : ℝ := 1 / (p.q - 1)
def c₀ (p : Parameters) : ℝ := 1 - 2 / p.q
def Δ (p : Parameters) : ℝ := p.q - p.α - 4 * (1 + p.lambda)

structure Valid (p : Parameters) : Prop where
  q_gt_one : 1 < p.q
  α_nonneg : 0 ≤ p.α
  θ_nonneg : 0 ≤ p.θ
  θ_le : p.θ ≤ p.c₀
  lambda_le : p.lambda ≤ 1
  delta_nonneg : 0 ≤ p.Δ

theorem Valid.lambda_pos {p : Parameters} (h : p.Valid) : 0 < p.lambda :=
  one_div_pos.mpr (sub_pos.mpr h.q_gt_one)

theorem Valid.q_ge_two {p : Parameters} (h : p.Valid) : 2 ≤ p.q := by
  have hl := h.lambda_le
  rw [lambda, div_le_iff₀ (sub_pos.mpr h.q_gt_one)] at hl
  linarith

theorem Valid.alpha_le_q {p : Parameters} (h : p.Valid) : p.α ≤ p.q := by
  have hΔ := h.delta_nonneg
  have hl := h.lambda_pos
  unfold Δ at hΔ
  linarith

def cutoff (p : Parameters) (f z u : ℝ) : ℝ :=
  max p.c₀ (((p.q - 1) * (z + u) - (f + u)) / p.q)

def inflation (p : Parameters) (f z u : ℝ) : ℝ :=
  (1 + p.lambda) * p.cutoff f z u

theorem cutoff_range {p : Parameters} (h : p.Valid) {f z u : ℝ}
    (hf : 0 ≤ f + u) (hz : z + u ≤ 1) :
    p.θ ≤ p.cutoff f z u ∧ p.cutoff f z u ≤ (p.q - 1) / p.q := by
  have hq : 0 < p.q := by linarith [h.q_gt_one]
  constructor
  · exact h.θ_le.trans (le_max_left ..)
  · unfold cutoff
    apply max_le
    · rw [c₀, sub_div]
      have hdiv : p.q / p.q = 1 := div_self hq.ne'
      rw [hdiv]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hq.le) _
    · apply div_le_div_of_nonneg_right _ hq.le
      have hh := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h.q_gt_one.le)
      linarith

/-- The normalized diameter charge in the manuscript's equation `eq:scalar`. -/
def childCharge (p : Parameters) (t f z u : ℝ) : ℝ :=
  let s := min t 1
  let τ := p.inflation f z u
  2 * τ + p.α * max p.θ s + 4 * max ((1 + p.lambda) * s - τ) 0 -
    2 * p.lambda * f + 2 * (z - u) +
    min (-p.q * t) (min (2 - p.q) (f - (p.q - 1) * z - p.q * u))

/-- Lemma `lem:scalar`, including the quantitative slack `-Δ c`. -/
theorem scalar_bound {p : Parameters} (h : p.Valid) {t f z u : ℝ}
    (hf : 0 ≤ f) (hu : 0 ≤ u) (hzu : z + u ≤ 1) :
    p.childCharge t f z u ≤ -p.Δ * p.cutoff f z u ∧
      -p.Δ * p.cutoff f z u ≤ 0 := by
  let c := p.cutoff f z u
  let s := min t 1
  let k := 1 + p.lambda
  let τ := k * c
  have hq : 0 < p.q := by linarith [h.q_gt_one]
  have hk : 0 ≤ k := by dsimp [k]; linarith [h.lambda_pos]
  obtain ⟨hθc, hcq⟩ := cutoff_range h (add_nonneg hf hu) hzu
  have hc₀ : 0 ≤ c := h.θ_nonneg.trans hθc
  have hc₁ : c ≤ 1 := hcq.trans ((div_le_iff₀ hq).2 (by linarith))
  have hst : s ≤ t := min_le_left ..
  have hcut : (p.q - 1) * (z + u) - (f + u) ≤ c * p.q :=
    (div_le_iff₀ hq).mp (le_max_right ..)
  have hscale : p.lambda * (p.q - 1) = 1 := by
    unfold lambda
    exact one_div_mul_cancel (sub_ne_zero.mpr h.q_gt_one.ne')
  have hbracket : z + u - τ - p.lambda * (f + u) ≤ 0 := by
    have hlq : p.lambda * p.q = k := by dsimp [k]; nlinarith
    calc
      z + u - τ - p.lambda * (f + u) =
          p.lambda * ((p.q - 1) * (z + u) - (f + u)) - p.lambda * (c * p.q) := by
        rw [mul_left_comm p.lambda c, hlq, mul_sub, ← mul_assoc, hscale, one_mul]
        dsimp [τ]
        ring
      _ ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left hcut h.lambda_pos.le)
  have hbound₀ : p.childCharge t f z u ≤
      2 * τ + p.α * max p.θ s + 4 * max (k * s - τ) 0 -
        2 * p.lambda * (f + u) + 2 * (z + u) - p.q * max t c := by
    have hbase : p.q * p.c₀ = p.q - 2 := by
      unfold c₀
      field_simp [hq.ne']
    have hmin : min (-p.q * t) (min (2 - p.q) (f - (p.q - 1) * z - p.q * u))
        ≤ -p.q * max t c := by
      rcases le_total t c with htc | hct
      · rw [max_eq_right htc]
        rcases le_total p.c₀ (((p.q - 1) * (z + u) - (f + u)) / p.q) with hle | hle
        · apply (min_le_right ..).trans ((min_le_right ..).trans ?_)
          have heq : c = ((p.q - 1) * (z + u) - (f + u)) / p.q :=
            max_eq_right hle
          have hc : c * p.q = (p.q - 1) * (z + u) - (f + u) := by
            rw [heq, div_mul_cancel₀ _ hq.ne']
          nlinarith
        · apply (min_le_right ..).trans ((min_le_left ..).trans ?_)
          have heq : c = p.c₀ := max_eq_left hle
          rw [heq]
          linarith
      · rw [max_eq_left hct]
        exact min_le_left ..
    have hcorr : 0 ≤ (4 - 2 * p.lambda) * u :=
      mul_nonneg (by linarith [h.lambda_le]) hu
    unfold childCharge inflation
    change _ + min _ _ ≤ _
    linarith
  refine ⟨hbound₀.trans ?_, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.delta_nonneg) hc₀⟩
  have hatC : 2 * τ + p.α * c - 2 * p.lambda * (f + u) + 2 * (z + u) -
      p.q * c ≤ -p.Δ * c := by
    unfold Δ
    change z + u - k * c - p.lambda * (f + u) ≤ 0 at hbracket
    dsimp [k] at hbracket
    dsimp [τ, k]
    nlinarith
  have hΔ := h.delta_nonneg
  change 0 ≤ p.q - p.α - 4 * k at hΔ
  rcases le_total t c with htc | hct
  · have hsc := hst.trans htc
    rw [max_eq_right htc, max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hsc hk))]
    have hm := mul_le_mul_of_nonneg_left (max_le hθc hsc) h.α_nonneg
    linarith
  · have hcs : c ≤ s := le_min hct hc₁
    have hθs' : p.θ ≤ s := hθc.trans hcs
    rw [max_eq_left hct, max_eq_right hθs',
      max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hcs hk))]
    have hd := mul_nonneg hΔ (sub_nonneg.mpr hcs)
    have hts := mul_le_mul_of_nonneg_left hst hq.le
    change _ ≤ -p.Δ * c
    dsimp [τ] at hatC ⊢
    nlinarith

end Parameters
end ATSP
