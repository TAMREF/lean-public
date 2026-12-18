import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Section 20. Finite parameter choice in logarithmic units. The block
count is a multiple of six. The same estimate handles limits too small
to invoke the construction. -/

noncomputable section
namespace DirectedSteiner.Lower

def blocksAt (y t A : ℝ) : ℕ := 6 * ⌊y / (6*t*A)⌋₊

variable {x y t A : ℝ}

private theorem block_bounds (hy : 0 ≤ y) (ht : 0 < t) (ha : 0 < A) :
    (blocksAt y t A:ℝ)*t*A ≤ y ∧ y ≤ ((blocksAt y t A:ℝ)+6)*t*A := by
  have hp : 0 < 6*t*A := by positivity
  have hf := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hy hp.le))
  have hg := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (y / (6*t*A)))
  unfold blocksAt
  push_cast
  constructor <;> linarith

theorem fit_limits (hy : 0 ≤ y) (hyx : y ≤ x) (ht : 0 < t) (ha : 0 < A)
    {C L E : ℝ} (hl : 2*C*L ≤ x) (he : 2*E ≤ A) :
    (blocksAt y t A:ℝ)*t*E ≤ y/2 ∧ C*L + (blocksAt y t A:ℝ)*t*E ≤ x := by
  have h := (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (blocksAt y t A:ℝ)*t by positivity)).trans (block_bounds hy ht ha).1
  constructor <;> linarith

theorem size_product (hy : 0 ≤ y) (hyx : y ≤ x) (ht : 0 < t) (ha : 0 < A)
    {R S c B : ℝ} {p₀ : ℕ} (hr : 1 ≤ R) (hc : 0 < c) (hb : t ≤ B*R)
    (lower : p₀ ≤ blocksAt y t A → c * (blocksAt y t A:ℝ) * x ≤ S) :
    x*y / (A*B*((p₀:ℝ)+6+1/c)) ≤ max x S * R := by
  have hx := hy.trans hyx
  have hM := hx.trans (le_max_left x S)
  have hB : 0 < B := pos_of_mul_pos_left (ht.trans_le hb) (zero_le_one.trans hr)
  have hp : x * (blocksAt y t A:ℝ) ≤ max x S * ((p₀:ℝ) + 1/c) := by
    rcases le_total p₀ (blocksAt y t A) with h|h
    · calc
        _ ≤ max x S * (1/c) := by
          rw [← mul_div_assoc,mul_one,le_div_iff₀ hc]
          linarith only [(lower h).trans (le_max_right x S)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hM
    · exact mul_le_mul (le_max_left _ _) ((Nat.cast_le.mpr h).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity) hM
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ x * (((blocksAt y t A:ℝ)+6)*t*A) :=
      mul_le_mul_of_nonneg_left (block_bounds hy ht ha).2 hx
    _ = (x * (blocksAt y t A:ℝ) + x*6)*t*A := by ring
    _ ≤ (max x S * ((p₀:ℝ)+1/c) + max x S*6)*(B*R)*A := by
      apply mul_le_mul_of_nonneg_right _ ha.le
      exact mul_le_mul (add_le_add hp (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by norm_num))) hb ht.le (by positivity)
    _ = _ := by ring

end DirectedSteiner.Lower
