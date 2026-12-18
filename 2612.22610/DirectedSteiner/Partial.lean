import DirectedSteiner.Inspect

/-! Apply the two-error threshold to any partial unit-cost solution,
then inspect only the final histories of the pruned projection. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
    [Fintype W] [Fintype C] [Nonempty C] [Fintype Z] [∀ i, Fintype (V i)]
    {P : Protocol V Z W C B} {η₀ η₁ : ℝ}

def budget (P : Protocol V Z W C B) := P.scale*(h+1)

omit [Nonempty C] in
theorem budget_pos (H : P.Laws η₀ η₁) : 0 < P.budget :=
  Nat.mul_pos (scale_pos H) (Nat.succ_pos _)

theorem partial_recovery (H : P.Laws η₀ η₁) {D : Finset P.UnitEdge}
    (ok : P.unitGraph.Valid D) (hf : (D.card:ℝ) <
      P.unitGraph.fraction D * P.budget / ((h+1:ℝ) * threshold h W C η₀ η₁)) :
    (P.inspect (P.denormalize D)).Nonempty := by
  have hp : (0:ℝ) < P.scale := Nat.cast_pos.mpr (scale_pos H)
  have ht := H.threshold_pos
  rw [budget,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,
    mul_comm (P.unitGraph.fraction D),mul_comm (↑h+1:ℝ),
    mul_div_mul_right _ _ (by positivity)] at hf
  apply detects H (Ports.projected _)
  apply lt_of_lt_of_le _ (Ports.project_fraction P.graph ok)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (projection H D) ht.le)
  rw [← mul_div_assoc,div_lt_iff₀ hp,mul_comm,mul_comm _ (P.scale:ℝ)]
  exact (lt_div_iff₀ ht).mp hf

end DirectedSteiner.Protocol
