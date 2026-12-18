import DirectedSteiner.Reopt.Savings

/-! One certified instance for all increases up to a given cap, with separation of its two promise values. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt


namespace Change
variable {X T : Type} [Fintype X] (R : Change X T)

theorem positive [Nonempty T] (hh : 0 < R.graph.height) : 0 < R.tree.card := by
  let t := Classical.arbitrary T
  have hn : R.graph.term t ≠ R.graph.root := by
    intro he
    have h := R.graph.finish t
    rw [he,R.graph.start] at h
    exact hh.ne h
  obtain ⟨u,_,he⟩ := (R.certificate.spans t).last hn
  exact card_pos.mpr ⟨_,he⟩

theorem apart [Nonempty T] {Γ : ℕ} (hg : 2 ≤ Γ) (hh : 0 < R.graph.height) :
    R.tree.card < Γ*R.tree.card :=
  (one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hg (R.positive hh))

end Change

namespace Frame
variable {X Y A T B : Type} {R : Frame X Y A T B} (H : R.Laws)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype T] [Fintype B]

abbrev Network (R : Frame X Y A T B) (Γₘ : ℕ) := R.plan.Vertex (R.plan.multiplier Γₘ)

def Laws.instanceAt (H : R.Laws) (Γₘ : ℕ) : Change (R.Network Γₘ) T :=
  H.protectedPlan.change (R.plan.multiplier Γₘ)

theorem Laws.height_pos (Γₘ : ℕ) : 0 < (H.instanceAt Γₘ).graph.height :=
  R.plan.increasing _ (show 0 < R.plan.height from Nat.succ_pos _)

theorem Laws.yes {Γ Γₘ : ℕ} (hg : 1 ≤ Γ)
    {D} (L : R.plan.Lift D) :
    (H.instanceAt Γₘ).Value Γ (H.instanceAt Γₘ).tree.card :=
  H.protectedPlan.cheap L _ hg

theorem Laws.better {Γ Γₘ : ℕ} (hg : Γ ≤ Γₘ)
    {F} (hs : (H.instanceAt Γₘ).Solution F)
    (hc : revised (H.instanceAt Γₘ).tree Γ F < Γ*(H.instanceAt Γₘ).tree.card) :
    R.plan.Useful Γ (R.plan.collapse (R.plan.multiplier Γₘ) F) :=
  H.protectedPlan.recover hg hs hc

theorem Laws.no {Γ Γₘ : ℕ} (hg : Γ ≤ Γₘ) (hn : ∀ D, R.plan.Useful Γ D → False) :
    (H.instanceAt Γₘ).Value Γ (Γ*(H.instanceAt Γₘ).tree.card) :=
  (H.instanceAt Γₘ).expensive (fun _ hs hc => hn _ (H.better hg hs hc))

end Frame
end DirectedSteiner.Reopt
