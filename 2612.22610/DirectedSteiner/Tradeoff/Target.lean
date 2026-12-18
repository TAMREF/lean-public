import DirectedSteiner.Tradeoff.Scale

/-! Rounding the single scale in Theorem 11.2. The height is written
as the ceiling of s divided by the target size exponent. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT

structure Target where
  γ : ℝ
  η : ℝ
  ratio : 0 ≤ γ
  time : 0 ≤ η
  budget : γ+η < 1

namespace Target
variable (P : Target) {s : ℕ}

def p := 1/(2-P.γ)
def result := (1+P.η)/(2-P.γ)

theorem gamma_lt : P.γ < 1 := by linarith [P.budget,P.time]
theorem denom : 1 < 2-P.γ := by linarith [P.gamma_lt]
theorem pos : 0 < P.p := one_div_pos.mpr (zero_lt_one.trans P.denom)
theorem below : P.p < 1 := (div_lt_one (zero_lt_one.trans P.denom)).mpr P.denom
theorem growth : 0 ≤ P.p*P.γ := mul_nonneg P.pos.le P.ratio
theorem small : P.p*P.γ < 1 :=
  (mul_le_of_le_one_left P.ratio P.below.le).trans_lt P.gamma_lt
theorem balance : 1+P.p*P.γ = P.p+P.p := by
  have hm : P.p*(2-P.γ) = 1 := div_mul_cancel₀ _ (zero_lt_one.trans P.denom).ne'
  linarith
theorem final_power : P.p*(1+P.η) = P.result := by unfold p result; ring

def space (s : ℕ) := (s:ℝ)^P.p * slack s
def gain (s : ℕ) := (s:ℝ)^(P.p*P.γ) * slack s
def height (s : ℕ) := ⌈(s:ℝ)/P.space s⌉₊
def samples (s : ℕ) := ⌈P.gain s⌉₊

theorem space_ge (hs : 0 < s) : 1 ≤ P.space s := by
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h₁ P.pos.le)
    (by exact_mod_cast slack_pos hs)

theorem gain_ge (hs : 0 < s) : (slack s:ℝ) ≤ P.gain s := by
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow h₁ P.growth)

theorem sample_le (hs : 0 < s) : (P.samples s:ℝ) ≤ 2*P.gain s :=
  round_up ((show (1:ℝ) ≤ slack s by exact_mod_cast slack_pos hs).trans (P.gain_ge hs))

theorem space_small : ∀ᶠ s : ℕ in atTop, P.space s ≤ s := by
  have h := absorbed (C:=1) (r:=1) (by norm_num) P.below
  simpa only [one_mul,Real.rpow_one,space] using h

theorem fits : ∀ᶠ s : ℕ in atTop, 2*(degree s*P.samples s) ≤ order s := by
  have h := absorbed (C:=2) (r:=2) (by norm_num) P.small
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with s he hs
  rw [Real.rpow_one,Real.rpow_two] at he
  have hd : (degree s:ℝ) ≤ slack s := by
    exact_mod_cast ((degree_width hs).trans (width_le _)).trans (margin _)
  have hb : (degree s:ℝ)*P.samples s ≤ s := by
    apply (mul_le_mul hd (P.sample_le hs) (by positivity) (by positivity)).trans
    exact (show (slack s:ℝ)*(2*P.gain s) = 2*(s:ℝ)^(P.p*P.γ)*(slack s:ℝ)^2 by
      unfold gain; ring).trans_le he
  have hx : degree s*P.samples s ≤ s := by exact_mod_cast hb
  have := order_lower s
  omega

structure Valid (P : Target) (s : ℕ) : Prop where
  positive : 0 < s
  size : P.space s ≤ s
  fits : 2*(degree s*P.samples s) ≤ order s

theorem admissible : ∀ᶠ s : ℕ in atTop, P.Valid s := by
  filter_upwards [P.space_small,P.fits,eventually_gt_atTop (0:ℕ)] with s hs hf hp
  exact ⟨hp,hs,hf⟩

theorem space_eq (hs : 0 < s) :
    (s:ℝ) * P.gain s = (s:ℝ)^P.p * P.space s := by
  have hp : (0:ℝ) < s := by positivity
  rw [gain,space,← mul_assoc,← mul_assoc,← Real.rpow_add hp P.p,P.balance.symm,
    Real.rpow_add hp,Real.rpow_one]

end Target
end DirectedSteiner.Tradeoff
