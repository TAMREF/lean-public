import DirectedSteiner.Rounding.Rounds
import DirectedSteiner.Powers
import Mathlib.Data.Nat.Log

/-! The sum of the discounted j-th roots is at most twice j times the first term. A Bernoulli inequality gives a direct telescoping proof. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

def scale (k j i : ℕ) : ℝ := ((k:ℝ) * discount i) ^ (j:ℝ)⁻¹

def batches (k : ℕ) := Nat.clog 2 k

variable {k j i : ℕ}

theorem batches_cover (k : ℕ) : k ≤ 2^batches k := Nat.le_pow_clog (by decide) _

theorem batches_pos (hk : 2 ≤ k) : 0 < batches k :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by rw [pow_zero]; omega)

theorem scale_zero (k j : ℕ) : scale k j 0 = (k:ℝ)^(j:ℝ)⁻¹ := by simp [scale,discount]

theorem scale_nn (k j i : ℕ) : 0 ≤ scale k j i :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (discount_pos i).le) _

theorem scale_pow (k i : ℕ) (hj : 0 < j) : scale k j i ^ j = k * discount i :=
  Real.rpow_inv_natCast_pow (mul_nonneg (Nat.cast_nonneg _) (discount_pos i).le) hj.ne'

theorem scale_one (hj : 0 < j) (hi : i < batches k) : 1 < scale k j i := by
  have hl := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hi
  by_contra! h
  have hu := pow_le_one₀ (scale_nn k j i) h (n:=j)
  rw [scale_pow _ _ hj,discount,mul_one_div,div_le_iff₀ (by positivity),one_mul] at hu
  exact hl.not_ge (by exact_mod_cast hu)

theorem decrease (k i : ℕ) (hj : 0 < j) :
    scale k j i ≤ 2*j*(scale k j i - scale k j (i+1)) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  let d : ℝ := 1/(2*j)
  have hd : d ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<2*j)).mpr (by linarith)
  have he : 2*(j:ℝ)*d = 1 := by unfold d; field_simp
  have hb : (1:ℝ)/2 ≤ (1-d)^j := by
    have hz := one_add_mul_le_pow (show -(2:ℝ) ≤ -d by linarith) j
    rw [sub_eq_add_neg]
    linarith only [he,hz]
  have hu : scale k j (i+1) ≤ scale k j i * (1-d) := by
    apply le_of_pow_le_pow_left₀ hj.ne' (mul_nonneg (scale_nn ..) (sub_nonneg.mpr hd))
    rw [mul_pow,scale_pow _ _ hj,scale_pow _ _ hj,discount_succ]
    exact (show (k:ℝ)*(discount i/2) = k*discount i*(1/2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg _) (discount_pos i).le))
  have h := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2*j by positivity)
  linarith only [h,congrArg (· * scale k j i) he]

theorem geometric (k m : ℕ) (hj : 0 < j) :
    ∑ i ∈ range m, scale k j i ≤ 2*j*(k:ℝ)^(j:ℝ)⁻¹ := by
  apply (sum_le_sum (fun i _ => decrease k i hj)).trans
  rw [← mul_sum,sum_range_sub',scale_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (scale_nn ..)) (by positivity)

theorem count_batches (k : ℕ) (hj : 0 < j) :
    (batches k : ℝ) ≤ 2*j*(k:ℝ)^(j:ℝ)⁻¹ := by
  apply le_trans _ (geometric k (batches k) hj)
  have he := sum_le_sum (s:=range (batches k)) (fun i hi => (scale_one hj (mem_range.mp hi)).le)
  simpa using he

end DirectedSteiner.Rounding
