import DirectedSteiner.Reopt.FrameColor
import DirectedSteiner.Reopt.FrameReach

/-! The specified branch spans all terminals. Its private incoming arcs and the auxiliary descendants give cuts. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Frame
variable {X Y A T B : Type} {R : Frame X Y A T B} (H : R.Laws)

variable [Fintype X] [Fintype A] [Fintype T] [Fintype B]

@[simp] theorem stock_set (R : Frame X Y A T B) (x : X) : stock x ∈ R.plan.supplied :=
  R.plan.in_supplied.mpr ⟨trivial,rfl⟩

@[simp] theorem close_set (R : Frame X Y A T B) (t : T) : close t ∈ R.plan.supplied :=
  R.plan.in_supplied.mpr ⟨trivial,rfl⟩

include H

omit [Fintype X] [Fintype A] [Fintype T] [Fintype B] in
theorem Laws.by_depth (P : Option X → Prop) (hr : P none)
    (hp : ∀ x, P (R.prev x) → P (some x)) : ∀ x, P x := by
  intro x
  induction h : R.time x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases x with
    | none => exact hr
    | some x =>
      apply hp
      rw [time_some,H.up] at h
      exact ih _ (by omega) _ rfl

theorem Laws.protectedPlan : R.plan.Protected where
  toColoring := H.coloring
  spans := by
    intro t
    have hh := H.by_depth (fun x => R.plan.Arrive R.plan.supplied (before x))
      .root (fun x ha => .step ha (R.stock_set x)) (some (R.post t))
    exact .step hh (R.close_set t)
  cut := by
    rintro ((x|t)|e) he
    · obtain ⟨t,ht⟩ := H.descendant x
      exact ⟨t,fun D _ ha => (ht D ha).hit⟩
    · refine ⟨t,fun D _ ha => ?_⟩
      rcases terminal_in ha with ⟨hc,_⟩|⟨b,hb,_,rfl⟩
      · exact ⟨_,hc,rfl⟩
      · exact ⟨_,hb,rfl⟩
    · exact nomatch (R.plan.in_supplied.mp he).2

end Frame
end DirectedSteiner.Reopt
