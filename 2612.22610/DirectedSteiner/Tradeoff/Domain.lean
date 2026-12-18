import DirectedSteiner.Tradeoff.Window
import DirectedSteiner.Tradeoff.Dyadic

/-! Only the vertex and construction bounds pay for local choices. The
terminal count fits the smaller of the two coordinates in the product. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT
namespace Saving

variable {P : Saving} {s l : ℕ}

namespace Window
variable (w : Window P s l)

theorem terminals : w.trial.termExponent ≤ (l:ℝ)^P.θ := by
  have hl := w.pos
  have hb : (l:ℝ)^P.beta = (l:ℝ)*(l:ℝ)^P.θ := by
    rw [beta,Real.rpow_add (by positivity),Real.rpow_one]
  change (groups s l:ℝ) * P.count s l * overhead s ≤ _
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hl : (0:ℝ) < l)
  calc
    _ ≤ (l:ℝ)*(2*(s/l:ℝ)*P.count s l*overhead s) := by
      gcongr
      exact w.group_upper
    _ = (P.count s l:ℝ)*(s*(2*overhead s)) := by field_simp
    _ ≤ (P.count s l:ℝ)*(s*slack s) := by
      gcongr
      exact pays w.positive
    _ ≤ _ := w.above.trans_eq hb

theorem sizes :
    w.trial.timeExponent ≤ index l ∧ w.trial.termExponent ≤ (index l:ℝ)^P.θ := by
  have hp : (1:ℝ) ≤ l := by exact_mod_cast w.pos
  have hl := Real.rpow_le_rpow_of_exponent_le hp P.one
  rw [Real.rpow_one] at hl
  constructor
  · rw [index_val,Pair.timeExponent]
    have hb : (s:ℝ)/w.trial.h ≤ l := w.block
    linarith only [hb,w.terminals,hl]
  · exact w.terminals.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (index_ge l))
      P.theta_pos.le)

include w in
theorem limit : w.trial.timeExponent ≤ 1207*(P.cut s:ℝ) := by
  apply w.sizes.1.trans
  rw [index_val]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w.high) (by norm_num)

end Window
end Saving
end DirectedSteiner.Tradeoff
