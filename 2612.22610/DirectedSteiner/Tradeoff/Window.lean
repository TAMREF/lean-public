import DirectedSteiner.Tradeoff.Scale

/-! Every trial in the window has enough samples and fits in the
field. These estimates hold simultaneously over the entire window. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT
namespace Saving

variable {P : Saving} {s l : ℕ}

structure Window (P : Saving) (s l : ℕ) : Prop where
  positive : 0 < s
  low : P.low s ≤ l
  high : l ≤ P.cut s
  short : P.cut s ≤ s

namespace Window
variable (w : Window P s l)
include w

theorem pos : 0 < l := by
  have he := (P.low_pos w.positive).trans w.low
  exact_mod_cast he

theorem upper : l ≤ s := w.high.trans w.short

theorem active : (s:ℝ)*(slack s:ℝ)^2 ≤ (l:ℝ)^P.beta := by
  rw [← P.low_power]
  exact Real.rpow_le_rpow (zero_le_one.trans (P.low_pos w.positive)) w.low P.beta_pos.le

theorem one : (1:ℝ) ≤ (s:ℝ)/l := by
  have := w.pos
  exact (one_le_div (by positivity)).mpr (Nat.cast_le.mpr w.upper)

theorem group_pos : 0 < groups s l := Nat.ceil_pos.mpr (zero_lt_one.trans_le w.one)

theorem group_small : groups s l ≤ s := by
  apply Nat.ceil_le.mpr
  have hl : (1:ℝ) ≤ l := by exact_mod_cast w.pos
  exact div_le_self (by positivity) hl

theorem group_upper : (groups s l:ℝ) ≤ 2*((s:ℝ)/l) := round_up w.one

theorem block : (s:ℝ)/groups s l ≤ l := by
  have := w.group_pos
  have hl := w.pos
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil ((s:ℝ)/l))

theorem enough : (slack s:ℝ) ≤ (l:ℝ)^P.beta / ((s:ℝ)*slack s) := by
  have hs := w.positive
  have ha := slack_pos hs
  rw [le_div_iff₀ (by positivity)]
  exact (show (slack s:ℝ)*(s*slack s) = s*(slack s:ℝ)^2 by ring).trans_le w.active

theorem samples : slack s ≤ P.count s l := Nat.le_floor w.enough

theorem count_pos : 0 < P.count s l := (slack_pos w.positive).trans w.samples

theorem above : (P.count s l:ℝ)*((s:ℝ)*slack s) ≤ (l:ℝ)^P.beta := by
  have hs := w.positive
  have ha := slack_pos hs
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem below : (l:ℝ)^P.beta ≤ 2*(P.count s l:ℝ)*((s:ℝ)*slack s) := by
  have hs := w.positive
  have ha := slack_pos hs
  have hx : (1:ℝ) ≤ slack s := by exact_mod_cast ha
  exact (div_le_iff₀ (by positivity)).mp (round_down (hx.trans w.enough))

theorem fits : 2*(degree s*P.count s l) ≤ order s := by
  have hs := w.positive
  have hd : (degree s:ℝ) ≤ slack s := by
    exact_mod_cast ((degree_width hs).trans (width_le _)).trans (margin _)
  have hl : (1:ℝ) ≤ l := by exact_mod_cast w.pos
  have hg : (l:ℝ)^P.beta ≤ (s:ℝ)^2 := by
    apply (Real.rpow_le_rpow_of_exponent_le hl P.beta_upper).trans
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr w.upper) _
  have hh : (degree s:ℝ)*P.count s l ≤ s := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hs : (0:ℝ) < s)
    calc
      _ ≤ (slack s:ℝ)*P.count s l*s := by gcongr
      _ = (P.count s l:ℝ)*(s*slack s) := by ring
      _ ≤ _ := (w.above.trans hg).trans_eq (sq _)
  have hx : degree s*P.count s l ≤ s := by exact_mod_cast hh
  have hy := order_lower s
  omega

def trial : Pair s where
  h := groups s l
  u := P.count s l
  positive := w.group_pos
  size := w.group_small
  samples := w.count_pos
  fits := w.fits

end Window
end Saving
end DirectedSteiner.Tradeoff
