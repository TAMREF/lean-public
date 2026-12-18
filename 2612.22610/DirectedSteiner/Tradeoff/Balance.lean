import DirectedSteiner.Tradeoff.Target

/-! The two rounded parameters have product at most four times s^p.
Only local enumeration pays the separate term s/h. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open SAT Filter
namespace Target
variable {P : Target} {s : ℕ}

namespace Valid

variable (v : P.Valid s)
include v

theorem pos : 1 ≤ (s:ℝ)/P.space s :=
  (one_le_div (zero_lt_one.trans_le (P.space_ge v.positive))).mpr v.size

theorem height_pos : 0 < P.height s := Nat.ceil_pos.mpr (zero_lt_one.trans_le v.pos)
theorem height_upper : P.height s ≤ s :=
  Nat.ceil_le.mpr (div_le_self (by positivity) (P.space_ge v.positive))

theorem samples_pos : 0 < P.samples s := Nat.ceil_pos.mpr
  (lt_of_lt_of_le (Nat.cast_pos.mpr (slack_pos v.positive)) (P.gain_ge v.positive))

def pair : Pair s where
  h := P.height s
  u := P.samples s
  positive := v.height_pos
  size := v.height_upper
  samples := v.samples_pos
  fits := v.fits

theorem product : (P.height s:ℝ)*P.samples s ≤ 4*(s:ℝ)^P.p := by
  have hx := zero_lt_one.trans_le (P.space_ge v.positive)
  apply (mul_le_mul (round_up v.pos) (P.sample_le v.positive) (by positivity) (by positivity)).trans
  calc
    _ = 4*((s:ℝ)*P.gain s)/P.space s := by ring
    _ ≤ 4*(s:ℝ)^P.p := by rw [P.space_eq v.positive]; field_simp; exact le_rfl

theorem blocks_le : (s:ℝ)/P.height s ≤ P.space s := by
  have hp := v.height_pos
  have hx := zero_lt_one.trans_le (P.space_ge v.positive)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hx).mp (Nat.le_ceil _)

theorem sizes : v.pair.timeExponent ≤ 1210*P.space s := by
  have hh : (overhead s:ℝ) ≤ slack s := Nat.cast_le.mpr (margin s)
  have ht : v.pair.termExponent ≤ 4*P.space s := by
    rw [space,← mul_assoc]
    exact mul_le_mul v.product hh (by positivity) (by positivity)
  have he : (s:ℝ)/v.pair.h ≤ P.space s := v.blocks_le
  rw [Pair.timeExponent]
  linarith only [he,ht]

theorem low {n : ℕ} (hn : 4*s ≤ n) : 1 ≤ lg n := by
  have := v.positive
  exact Encoding.log_one (by exact_mod_cast (by omega : 2 ≤ n))

theorem log_size {n : ℕ} (hn : 4*s ≤ n) (hx : lg n ≤ v.pair.timeExponent) :
    lg (lg n) ≤ 11+lg s := by
  have hs := v.positive
  have hy : lg n ≤ two 11 * s := by
    have h : two 11 = 2048 := by
      rw [show (11:ℝ) = (↑(11:ℕ):ℝ) by norm_num,two_nat]; norm_num
    rw [h]
    linarith [v.sizes,v.size,Nat.cast_nonneg (α:=ℝ) s]
  apply (log_mono (zero_lt_one.trans_le (v.low hn)) hy).trans_eq
  exact (Real.logb_mul (two_pos _).ne' (by positivity : (s:ℝ) ≠ 0)).trans
    (congrArg (· + lg s) (log_two _))

end Valid
end Target
end DirectedSteiner.Tradeoff
