import DirectedSteiner.Rounding.Shape
import DirectedSteiner.Rounding.Geometric

/-! Round-dependent branching factors and their discounted congestion. The ceiling estimates are valid at depth one as well. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

def inner (k j i : ℕ) := max 2 ⌈scale k j i⌉₊

def outer (k j i : ℕ) := max 2 ⌈(k:ℝ) / (inner k j i : ℝ)^(j-1)⌉₊

theorem inner_pos (k j i : ℕ) : 0 < inner k j i := lt_of_lt_of_le (by decide) (le_max_left _ _)
theorem outer_pos (k j i : ℕ) : 0 < outer k j i := lt_of_lt_of_le (by decide) (le_max_left _ _)

variable {k j i : ℕ}

def varying (k : ℕ) (hj : 0 < j) (i : ℕ) :=
  Shape.grid hj (inner_pos k j i) (outer_pos k j i)

def fixed (k : ℕ) (hj : 0 < j) :=
  Shape.grid hj (inner_pos k j 0) (inner_pos k j 0)

theorem inner_ge (k j i : ℕ) : scale k j i ≤ inner k j i :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

theorem fixed_wide (k : ℕ) (hj : 0 < j) : k ≤ (fixed k hj).width 0 := by
  rw [fixed,Shape.top,← pow_succ',Nat.sub_add_cancel hj]
  have he := pow_le_pow_left₀ (scale_nn ..) (inner_ge k j 0) j
  rw [scale_pow _ _ hj,show discount 0 = 1 by simp [discount],mul_one] at he
  exact_mod_cast he

theorem varying_wide (k i : ℕ) (hj : 0 < j) : k ≤ (varying k hj i).width 0 := by
  have hp : (0:ℝ) < inner k j i := by exact_mod_cast inner_pos k j i
  have he : (k:ℝ) / (inner k j i : ℝ)^(j-1) ≤ outer k j i :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have h := (div_le_iff₀ (by positivity)).mp he
  rw [varying,Shape.top]
  exact_mod_cast h

theorem ceiling_two {x : ℝ} (hx : 0 ≤ x) :
    ((max 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ x+2 := by
  rw [Nat.cast_max,Nat.cast_ofNat]
  exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hx])

theorem inner_le (hj : 0 < j) (hi : i < batches k) :
    (inner k j i : ℝ) ≤ 2*scale k j i := by
  have h := scale_one hj hi
  rw [inner,Nat.cast_max,Nat.cast_ofNat]
  exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one (scale_nn k j i)])

theorem outer_le (hj : 0 < j) (hi : i < batches k) :
    discount i * outer k j i ≤ 3*scale k j i := by
  have hp : (0:ℝ) < inner k j i := by exact_mod_cast inner_pos k j i
  have hq := discount_pos i
  have he : discount i * ((k:ℝ) / (inner k j i:ℝ)^(j-1)) ≤ scale k j i := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (discount i),← scale_pow _ _ hj]
    have h := pow_le_pow_left₀ (scale_nn ..) (inner_ge k j i) (j-1)
    apply le_trans _ (mul_le_mul_of_nonneg_left h (scale_nn ..))
    rw [← pow_succ',Nat.sub_add_cancel hj]
  apply (mul_le_mul_of_nonneg_left (ceiling_two (x:=(k:ℝ) / (inner k j i:ℝ)^(j-1))
    (by positivity)) hq.le).trans
  linarith only [he,discount_le i,scale_one hj hi]

theorem fixed_budget (k i : ℕ) (hj : 0 < j) :
    budget (fixed k hj) (discount i) ≤ 2*j*(inner k j 0 : ℝ) := by
  rw [fixed,Shape.budget_eq]
  linarith only [mul_le_mul_of_nonneg_right (discount_le i)
    (Nat.cast_nonneg (α:=ℝ) (inner k j 0))]

theorem varying_budget (hj : 0 < j) (hi : i < batches k) :
    budget (varying k hj i) (discount i) ≤ 6*j*scale k j i := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [varying,Shape.budget_eq]
  linarith only [outer_le hj hi,mul_le_mul_of_nonneg_left (inner_le hj hi) (sub_nonneg.mpr h1),
    mul_nonneg (sub_nonneg.mpr h1) (scale_nn k j i)]

theorem total_budget (k : ℕ) (hj : 0 < j) :
    ∑ i ∈ range (batches k), budget (varying k hj i) (discount i) ≤
      12*(j:ℝ)^2*(k:ℝ)^(j:ℝ)⁻¹ := by
  apply (sum_le_sum (fun i hi => varying_budget hj (mem_range.mp hi))).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geometric k (batches k) hj) (by positivity)).trans_eq (by ring)

theorem inner_zero (hk : 2 ≤ k) (hj : 0 < j) :
    inner k j 0 = ⌈(k:ℝ)^(j:ℝ)⁻¹⌉₊ := by
  have h := scale_one hj (batches_pos hk)
  rw [inner,max_eq_right (show 2 ≤ ⌈scale k j 0⌉₊ by
    have hh := h.trans_le (Nat.le_ceil _)
    exact_mod_cast (show (1:ℝ) < ⌈scale k j 0⌉₊ from hh)),scale_zero]

end DirectedSteiner.Rounding
