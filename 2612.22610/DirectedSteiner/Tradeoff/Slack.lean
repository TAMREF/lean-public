import DirectedSteiner.SAT.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! An integer margin A equal to the square of the uniform overhead.
Its precise growth is immaterial to either tradeoff. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT

def slack (s : ℕ) := overhead s ^ 2

variable {s h : ℕ}

theorem width_le (s : ℕ) : width s ≤ overhead s := Nat.le_self_pow (by decide) _
theorem base_large (hs : 0 < s) : 256 ≤ overhead s := (width_large hs).trans (width_le _)
theorem bits_le (s : ℕ) : bits s ≤ overhead s := (bits_width s).trans (width_le s)
theorem margin (s : ℕ) : overhead s ≤ slack s := Nat.le_self_pow (by decide) _

theorem log_le (hs : 0 < s) : lg s ≤ overhead s :=
  (log_bits hs).trans (Nat.cast_le.mpr (bits_le _))

theorem base_top : Tendsto (fun s : ℕ => (overhead s:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun s => Nat.cast_le.mpr (bits_le s)) bits_top

theorem slack_top : Tendsto (fun s : ℕ => (slack s:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun s => Nat.cast_le.mpr (margin s)) base_top

theorem slack_pos (hs : 0 < s) : 1 ≤ slack s :=
  (show 1 ≤ 256 by decide).trans ((base_large hs).trans (margin _))

theorem pays (hs : 0 < s) : 2*(overhead s:ℝ) ≤ slack s := by
  have he : 2 ≤ overhead s := by have := base_large hs; omega
  unfold slack
  exact_mod_cast (Nat.mul_le_mul_right (overhead s) he).trans_eq (sq _).symm

theorem slack_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℕ in atTop, (slack s:ℝ) ≤ (s:ℝ)^a := by
  filter_upwards [subpolynomial (show 0 < a/2 by positivity),
    eventually_gt_atTop (0:ℕ)] with s hx hs
  rw [slack,Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) hx 2).trans_eq
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ s)]
  congr 1; push_cast; ring

theorem absorbed {C p q r : ℝ} (hr : 0 ≤ r) (hp : p < q) :
    ∀ᶠ s : ℕ in atTop, C*(s:ℝ)^p*(slack s:ℝ)^r ≤ (s:ℝ)^q := by
  let a := (q-p)/(1+r)
  have ha : 0 < a := by unfold a; exact div_pos (by linarith) (by linarith)
  have hb := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [slack_small ha,hb.eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℕ)] with s hx hc hs
  change C ≤ (s:ℝ)^a at hc
  have hs' : (0:ℝ) < s := by positivity
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
    (Real.rpow_le_rpow (by positivity) hx hr) (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_mul hs'.le,← Real.rpow_add hs',← Real.rpow_add hs']
  have he : a+p+a*r = q := by
    have hm : a*(1+r) = q-p := div_mul_cancel₀ _ (by linarith)
    linarith
  rw [he]

theorem log_height (hs : 0 < s) (hh : h ≤ s) :
    lg (3*((h:ℝ)+1)) ≤ 3 + lg s := by
  have hx : 3*((h:ℝ)+1) ≤ 8*s := by exact_mod_cast (by omega : 3*(h+1) ≤ 8*s)
  apply (log_mono (by positivity) hx).trans_eq
  have he : two 3 = 8 := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,two_nat]; norm_num
  rw [← he]
  exact (Real.logb_mul (two_pos _).ne' (by positivity : (s:ℝ) ≠ 0)).trans
    (congrArg (· + lg s) (log_two _))

theorem height_small (hs : 0 < s) (hh : h ≤ s) : lg (3*((h:ℝ)+1)) < (slack s:ℝ)/2 := by
  have hb : (256:ℝ) ≤ overhead s := by exact_mod_cast base_large hs
  rw [slack,Nat.cast_pow]
  nlinarith [log_height hs hh,log_le hs]

end DirectedSteiner.Tradeoff
