import DirectedSteiner.Tradeoff.Dominance
import DirectedSteiner.Tradeoff.Program

/-! Uniformly absorb the single-call time and the processing costs
into an arbitrary positive increase of the final exponent. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open SAT Filter

theorem process_cost {t n : ℕ} {b C a τ : ℝ} (hb : 1 ≤ b) (hc : 0 < C) (ha : 1 ≤ a)
    (ht : lg t ≤ b) (hn : lg n ≤ b) (hn' : 0 ≤ lg n) (hτ : τ ≤ C*(lg n)^a) :
    (t:ℝ) + (n:ℝ)^6 + two τ ≤ two ((C+8)*b^a) := by
  have hp := zero_le_one.trans hb
  have hr : b ≤ b^a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb ha
  have ho := hb.trans hr
  let w := (C+6)*b^a
  have hw : 6*b ≤ w := by
    unfold w
    nlinarith
  have hl : τ ≤ w := by
    apply hτ.trans
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow hn' hn (by linarith))
      (by have := zero_le_one.trans ha; positivity) (by linarith)
  have he : (n:ℝ)^6 ≤ two w := by
    apply (pow_le_pow_left₀ (by positivity) (Program.power_bound hn) 6).trans
    rw [two_pow]
    exact two_mono.monotone (by push_cast; linarith)
  have hu : (t:ℝ) ≤ two w :=
    (Program.power_bound ht).trans (two_mono.monotone (by linarith))
  apply le_trans _ (two_mono.monotone (show w+(1+1) ≤ (C+8)*b^a by unfold w; linarith))
  rw [two_add,two_add,two_one]
  linarith [two_mono.monotone hl,two_pos w]

namespace Target
variable (P : Target)

theorem time_bound (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, (C+8)*(1210*P.space s)^(1+P.η) ≤ (s:ℝ)^(P.result+δ) := by
  have he := absorbed (C:=(C+8)*(1210:ℝ)^(1+P.η)) (r:=1+P.η) (by linarith [P.time])
    (show P.result < P.result+δ by linarith)
  filter_upwards [he] with s hs
  rw [space,Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by positivity)
    (by positivity),← Real.rpow_mul (by positivity),P.final_power]
  exact (by ring : (C+8)*((1210:ℝ)^(1+P.η)*((s:ℝ)^P.result*(slack s:ℝ)^(1+P.η))) =
    (C+8)*(1210:ℝ)^(1+P.η)*(s:ℝ)^P.result*(slack s:ℝ)^(1+P.η)).trans_le hs

end Target
end DirectedSteiner.Tradeoff
