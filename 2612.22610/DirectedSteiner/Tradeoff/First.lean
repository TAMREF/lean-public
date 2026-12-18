import DirectedSteiner.Tradeoff.Dyadic

/-! The product upper bound applies to the first scale and every larger
one. The first trial fits the time cutoff without a smoothness assumption. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT
namespace Saving

variable {P : Saving} {s l : ℕ}

variable {B : Bounds} {C : ℝ}

structure Ready (P : Saving) (B : Bounds) (s : ℕ) (C : ℝ) : Prop where
  positive : 0 < s
  short : P.cut s ≤ s
  constant : 0 < C
  margin : 8*(C*(2414:ℝ)^(P.beta-P.ε)) ≤ slack s
  bound : ∀ x : ℕ, P.low s ≤ x →
    B.time P.θ x * B.quality P.θ x ≤ C*(x:ℝ)^(P.beta-P.ε)

theorem ready (hh : B.Product P.θ P.ε) : ∀ᶠ s : ℕ in atTop, ∃ C, Ready P B s C := by
  obtain ⟨C,hC,h⟩ := hh
  obtain ⟨x,hx⟩ := eventually_atTop.1 h
  filter_upwards [P.cut_small,eventually_gt_atTop (0:ℕ),
    P.low_top.eventually (eventually_ge_atTop (x:ℝ)),
    slack_top.eventually (eventually_ge_atTop (8*(C*(2414:ℝ)^(P.beta-P.ε))))]
    with s hs hp hl ha
  exact ⟨C,hp,hs,hC,ha,fun y hy => hx y (Nat.cast_le.mp (hl.trans hy))⟩

theorem saved_power (P : Saving) {x : ℝ} (hx : 0 ≤ x) :
    x^(P.beta-P.ε) = (x^P.beta)^P.power := by
  rw [← Real.rpow_mul hx,power,mul_div_cancel₀ _ P.beta_pos.ne']

theorem first_power (P : Saving) (hs : 0 < s) :
    (index (P.first s):ℝ)^(P.beta-P.ε) ≤
      (2414:ℝ)^(P.beta-P.ε)*((s:ℝ)^P.power*(slack s:ℝ)^2) := by
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hs
  have hl := P.low_pos hs
  have hu : (index (P.first s):ℝ) ≤ 2414*P.low s := by
    rw [index_val]; linarith [P.first_le hs]
  apply (Real.rpow_le_rpow (by positivity) hu P.saved_pos.le).trans
  rw [Real.mul_rpow (by norm_num) (by linarith),P.saved_power (x:=P.low s) (by linarith),
    P.low_power,Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ha) P.power_lt.le).trans_eq
    (Real.rpow_one _)

namespace Ready
variable (r : Ready P B s C)
include r

theorem first_fast : P.Fast B s (P.first s) := by
  let x := index (P.first s)
  have hp := r.positive
  have hx : P.low s ≤ x := (P.first_ge s).trans (Nat.cast_le.mpr (index_ge _))
  have ht := (B.time_lower P.θ x)
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hp
  have hm : C*(2414:ℝ)^(P.beta-P.ε) ≤ (slack s:ℝ)^2 := by
    have hv := r.margin
    nlinarith
  calc
    B.time P.θ x ≤ B.time P.θ x * B.quality P.θ x :=
      le_mul_of_one_le_right ((Nat.cast_nonneg _).trans ht) (B.one ..)
    _ ≤ _ := r.bound x hx
    _ ≤ C*((2414:ℝ)^(P.beta-P.ε)*((s:ℝ)^P.power*(slack s:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (P.first_power hp) r.constant.le
    _ = (C*(2414:ℝ)^(P.beta-P.ε))*((s:ℝ)^P.power*(slack s:ℝ)^2) := by ring
    _ ≤ (slack s:ℝ)^2*((s:ℝ)^P.power*(slack s:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (s:ℝ)^P.power*(slack s:ℝ)^4 := by ring
    _ ≤ _ := P.cut_lower s

end Ready
end Saving
end DirectedSteiner.Tradeoff
