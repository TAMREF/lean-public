import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Binary powers, logarithms and finite averages used in the quantitative reductions. -/

noncomputable section
open Finset
namespace DirectedSteiner

def two (x : ℝ) := (2:ℝ)^x
def lg (x : ℝ) := Real.logb 2 x

theorem two_pos (x : ℝ) : 0 < two x := Real.rpow_pos_of_pos (by norm_num) _
theorem two_nonneg (x : ℝ) : 0 ≤ two x := (two_pos _).le

theorem two_mono : StrictMono two := fun _ _ h =>
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h

@[simp] theorem two_zero : two 0 = 1 := Real.rpow_zero _
@[simp] theorem two_one : two 1 = 2 := Real.rpow_one _
theorem two_nat (n : ℕ) : two n = 2^n := Real.rpow_natCast _ n
theorem two_add (x y : ℝ) : two (x+y) = two x*two y := Real.rpow_add (by norm_num) _ _
theorem two_neg (x : ℝ) : two (-x) = (two x)⁻¹ := Real.rpow_neg (by norm_num) _
theorem two_sub (x y : ℝ) : two (x-y) = two x / two y := by
  rw [sub_eq_add_neg,two_add,two_neg,div_eq_mul_inv]
theorem two_pow (x : ℝ) (n : ℕ) : two x ^ n = two (x*n) :=
  (Real.rpow_mul_natCast (by norm_num) _ _).symm
theorem two_log {x : ℝ} (hx : 0 < x) : two (lg x) = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx
@[simp] theorem log_two (x : ℝ) : lg (two x) = x :=
  Real.logb_rpow (by norm_num) (by norm_num)
theorem log_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le (by norm_num) hx h
theorem two_le {x y : ℝ} (hy : 0 < y) : two x ≤ y ↔ x ≤ lg y := by
  rw [← two_mono.le_iff_le (a:=x) (b:=lg y),two_log hy]
theorem le_two {x y : ℝ} (hx : 0 < x) : x ≤ two y ↔ lg x ≤ y := by
  rw [← two_mono.le_iff_le (a:=lg x) (b:=y),two_log hx]

theorem product_mean {I : Type} [Fintype I] (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {b : ℝ} (hb : 0 < b) (h : ∑ i, a i ≤ Fintype.card I * b) :
    ∏ i, a i ≤ b ^ Fintype.card I := by
  let w (i : I) := a i/b - 1
  have h₀ : ∑ i, w i ≤ 0 := by
    simp only [w,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one,card_univ]
    exact sub_nonpos.mpr ((div_le_iff₀ hb).mpr h)
  have h₁ (i : I) : a i ≤ b * Real.exp (w i) := by
    rw [mul_comm]
    apply (div_le_iff₀ hb).mp
    have hf := Real.add_one_le_exp (w i)
    simpa only [w,sub_add_cancel] using hf
  calc
    _ ≤ ∏ i, (b*Real.exp (w i)) := prod_le_prod₀ (fun i _ => ha i) (fun i _ => h₁ i)
    _ = b^Fintype.card I * Real.exp (∑ i, w i) := by
      rw [prod_mul_distrib,prod_const,card_univ,Real.exp_sum]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr h₀)

end DirectedSteiner
