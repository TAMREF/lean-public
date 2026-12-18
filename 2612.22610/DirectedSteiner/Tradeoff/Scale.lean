import DirectedSteiner.Tradeoff.Slack
import DirectedSteiner.Tradeoff.Envelope

/-! Rounded trial parameters. Each usable pair defines the Section 10
instance without any input about the approximation's performance. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT

structure Pair (s : ℕ) where
  h : ℕ
  u : ℕ
  positive : 0 < h
  size : h ≤ s
  samples : 0 < u
  fits : 2*(degree s*u) ≤ order s

instance {s : ℕ} (t : Pair s) : NeZero t.h := ⟨t.positive.ne'⟩

def Pair.termExponent {s : ℕ} (t : Pair s) : ℝ := t.h*t.u*(overhead s:ℝ)
def Pair.timeExponent {s : ℕ} (t : Pair s) : ℝ :=
  1206*((s:ℝ)/t.h) + t.termExponent

theorem round_up {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x :=
  (Nat.ceil_lt_add_one (show 0 ≤ x by linarith)).le.trans (by linarith)

theorem round_down {x : ℝ} (hx : 1 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by
  have h : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  linarith [Nat.lt_floor_add_one x]

structure Saving where
  θ : ℝ
  ε : ℝ
  positive : 0 < ε
  le : ε ≤ θ
  one : θ ≤ 1

namespace Saving
variable (P : Saving)
def beta := 1+P.θ
def power := (P.beta-P.ε)/P.beta

theorem theta_pos : 0 < P.θ := P.positive.trans_le P.le
theorem beta_lower : 1 < P.beta := by unfold beta; linarith [P.theta_pos]
theorem beta_upper : P.beta ≤ 2 := by unfold beta; linarith [P.one]
theorem beta_pos : 0 < P.beta := zero_lt_one.trans P.beta_lower
theorem saved : 1 ≤ P.beta-P.ε := by unfold beta; linarith [P.le]
theorem saved_pos : 0 < P.beta-P.ε := zero_lt_one.trans_le P.saved
theorem power_pos : 0 < P.power := div_pos P.saved_pos P.beta_pos
theorem power_lt : P.power < 1 :=
  (div_lt_one P.beta_pos).mpr (sub_lt_self _ P.positive)
theorem formula : P.power = 1-P.ε/(1+P.θ) := by
  rw [power,sub_div,div_self P.beta_pos.ne']; rfl

def cut (s : ℕ) := ⌈(s:ℝ)^P.power * (slack s:ℝ)^4⌉₊
def low (s : ℕ) := ((s:ℝ)*(slack s:ℝ)^2)^P.beta⁻¹
def count (s l : ℕ) := ⌊(l:ℝ)^P.beta / ((s:ℝ)*slack s)⌋₊
def groups (s l : ℕ) := ⌈(s:ℝ)/l⌉₊

theorem cut_lower (s : ℕ) : (s:ℝ)^P.power * (slack s:ℝ)^4 ≤ P.cut s :=
  Nat.le_ceil _

theorem cut_upper {s : ℕ} (hs : 0 < s) :
    (P.cut s:ℝ) ≤ 2*(s:ℝ)^P.power * (slack s:ℝ)^4 := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hs
  rw [mul_assoc]
  exact round_up (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hp P.power_pos.le)
    (one_le_pow₀ ha))

theorem cut_small : ∀ᶠ s : ℕ in atTop, P.cut s ≤ s := by
  filter_upwards [absorbed (C:=2) (r:=(4:ℕ)) (by positivity) P.power_lt,
    eventually_gt_atTop (0:ℕ)] with s he hs
  rw [Real.rpow_one,Real.rpow_natCast] at he
  exact_mod_cast (P.cut_upper hs).trans he

theorem low_power (s : ℕ) : (P.low s)^P.beta = (s:ℝ)*(slack s:ℝ)^2 :=
  Real.rpow_inv_rpow (by positivity) P.beta_pos.ne'

theorem low_pos {s : ℕ} (hs : 0 < s) : 1 ≤ P.low s := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hs
  exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ ha))
    (inv_nonneg.mpr P.beta_pos.le)

theorem low_top : Tendsto P.low atTop atTop := by
  apply tendsto_atTop_mono' _ _
    ((tendsto_rpow_atTop (inv_pos.mpr P.beta_pos)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with s hs
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hs
  exact Real.rpow_le_rpow (Nat.cast_nonneg s)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)) (inv_nonneg.mpr P.beta_pos.le)

end Saving
end DirectedSteiner.Tradeoff
