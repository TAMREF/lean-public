import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! Elementary logarithm inequalities and the binary relative-entropy estimate.
No assumption of a nonzero complement is made in the binary estimate. -/

noncomputable section
open Real Finset
namespace GroupSteiner

/-- All information quantities are measured in bits. -/
abbrev lg : ℝ → ℝ := Real.logb 2

theorem two_gt_one : (1:ℝ) < 2 := by norm_num

theorem lg_two : lg 2 = 1 := logb_self_eq_one two_gt_one

theorem lg_pow_two (a : ℕ) : lg (2 ^ a) = a := by
  unfold lg
  rw [Real.logb_pow, Real.logb_self_eq_one two_gt_one, mul_one]

@[simp] theorem lg_one : lg 1 = 0 := Real.logb_one
@[simp] theorem lg_zero : lg 0 = 0 := Real.logb_zero

theorem lg_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    lg (a*b) = lg a + lg b := Real.logb_mul ha hb

theorem lg_div {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    lg (a/b) = lg a - lg b := Real.logb_div ha hb

theorem lg_pow (a : ℝ) (n : ℕ) : lg (a^n) = n * lg a := Real.logb_pow _ _ _

theorem lg_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : lg a ≤ lg b :=
  Real.logb_le_logb_of_le two_gt_one ha hab

theorem lg_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ lg a :=
  Real.logb_nonneg two_gt_one ha

theorem lg_exp_one : lg (Real.exp 1) = 1 / Real.log 2 := by
  unfold lg Real.logb
  rw [Real.log_exp]

theorem lg_e_pos : 0 < lg (Real.exp 1) := by
  rw [lg_exp_one]
  exact one_div_pos.mpr (Real.log_pos two_gt_one)

theorem lg_e_lt_two : lg (Real.exp 1) < 2 := by
  rw [lg_exp_one, div_lt_iff₀ (Real.log_pos two_gt_one)]
  linarith [Real.log_two_gt_d9]

/-- Tangent bound, including the zero-mass endpoint. -/
theorem gibbs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a - b) * lg (Real.exp 1) ≤ a * lg (a / b) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa using (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) lg_e_pos.le)
  rw [lg_exp_one]
  unfold lg Real.logb
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (Real.log_pos two_gt_one), mul_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb h)
  rw [Real.log_div hb.ne' h.ne'] at hlog
  rw [Real.log_div h.ne' hb.ne']
  have aux := (mul_le_mul_of_nonneg_left hlog h.le)
  rw [mul_sub a (b / a), mul_div_cancel₀ _ h.ne'] at aux
  linarith

def binaryKL (u δ : ℝ) : ℝ :=
  u * lg (u / δ) + (1-u) * lg ((1-u) / (1-δ))

theorem binaryKL_nonneg {u δ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1) : 0 ≤ binaryKL u δ := by
  unfold binaryKL
  linarith [gibbs hu hd, gibbs (sub_nonneg.mpr hu') (sub_pos.mpr hd')]

theorem binaryKL_lower {β δ : ℝ} (hb : β ≤ 1) (hd : 0 < δ) (hd' : δ < 1) :
    β * (lg (β / δ) - lg (Real.exp 1)) ≤ binaryKL β δ := by
  unfold binaryKL
  linarith [gibbs (sub_nonneg.mpr hb) (sub_pos.mpr hd'), mul_pos hd lg_e_pos]

theorem six_lt_kl_bound {β δ : ℝ} (hd : 0 < δ) (h : 256 * δ ≤ β) :
    6 * β < β * (lg (β / δ) - lg (Real.exp 1)) := by
  have hm := lg_mono (a := (2:ℝ)^8) (b := β / δ) (by positivity)
    ((le_div_iff₀ hd).mpr (by norm_num; exact h))
  rw [lg_pow_two] at hm
  norm_num at hm
  rw [mul_comm (6:ℝ)]
  exact mul_lt_mul_of_pos_left (by linarith [lg_e_lt_two]) (by linarith)

theorem binaryKL_gt_six {β δ : ℝ} (hb : β ≤ 1) (hd : 0 < δ)
    (h : 256 * δ ≤ β) : 6 * β < binaryKL β δ :=
  (six_lt_kl_bound hd h).trans_le (binaryKL_lower hb hd (by linarith))

end GroupSteiner
