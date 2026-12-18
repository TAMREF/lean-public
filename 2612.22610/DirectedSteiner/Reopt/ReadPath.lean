import DirectedSteiner.Reopt.Ordinary

/-! Any actual path in the new branch projects to an ordinary path. A surviving new terminal path, even to an auxiliary terminal, must use a first decision. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}
variable [Fintype W] [Fintype C]
variable [Fintype Z] [∀ i, Fintype (V i)]

variable {U : Reader P} {D : Finset (EdgeID P)}

def identify : Actual P → Node V Z W C
  | .state s => .inl s
  | .pay d => decideAt d
  | .port p => finalAt p.1

def follows (D : Finset (EdgeID P)) :
    Point (Given P) (Actual P) (Ends P) → Prop
  | .inl (some (.inr y)) => Reach origin (ordinaryArcs D) (identify y)
  | _ => True

theorem path {x} (hr : (layout U).plan.Arrive D x) : follows D x := by
  induction hr with
  | root => exact trivial
  | @step e _ he ih =>
    rcases e with e|a|b
    · cases e <;> exact trivial
    · rcases a with _|d|⟨d,z⟩|p
      · exact Reach.root
      · exact Reach.step (u:=parent d) ih (in_ordinary.mpr (Or.inl ⟨d,he,rfl⟩))
      · exact Reach.step (u:=decideAt d) ih
          (in_ordinary.mpr (Or.inr (Or.inl ⟨d,z.val,z.property,rfl,rfl⟩)))
      · exact ih
    · exact trivial

theorem port_arrival {b : Last P} (hr : (layout U).plan.Arrive D (after (some (port b)))) :
    ∃ z, Reach origin (ordinaryArcs D) (finalAt z) := by
  rcases b with ⟨z,r⟩|⟨z,j⟩ <;> exact ⟨z,path hr⟩

theorem real_arrival {b : Last P} {t : Terminal h W C}
    (hr : (layout U).plan.Arrive D (after (some (port b)))) (he : label U b = .inl t) :
    t ∈ P.graph.reached (ordinaryArcs D) := by
  rcases b with ⟨z,⟨c,b,hb⟩⟩|p
  · obtain rfl := Sum.inl.inj he
    exact P.graph.mem_reached.mpr (Reach.step (u:=finalAt z) (path hr)
      (in_ordinary.mpr (Or.inr (Or.inr ⟨z,c,b,hb,rfl,rfl⟩))))
  · cases he

theorem positive {Γ : ℕ} {δ : ℝ} (H : P.Laws δ δ)
    (hu : (layout U).plan.Useful Γ D) :
    0 < (layout U).plan.bill ((layout U).plan.fresh D) := by
  let : Nonempty W := Fintype.card_pos_iff.mp H.pos
  obtain ⟨b,_,hr⟩ := (laws U).fresh_terminal hu
  obtain ⟨z,hz⟩ := port_arrival (b:=b) hr
  obtain ⟨v,hv⟩ := extract (valid D) hz
  let i : Fin h := ⟨0,H.stages⟩
  have hp := purchased (hv i).2.1
  have hh : (layout U).plan.cost (purchase P (action z i (v i))) ≤
      (layout U).plan.bill ((layout U).plan.fresh D) := pay_le hp
  rw [purchase_cost] at hh
  exact (pow_pos H.pos _).trans_le hh

theorem old_port (hs : (layout U).plan.Spans D) {t : Terminal h W C}
    (ht : t ∉ P.graph.reached (ordinaryArcs D)) :
    (layout U).plan.Arrive D (before (some (.state ⟨Fin.last h,t.2⟩))) := by
  rcases terminal_in (hs (.inl t)) with ⟨_,ha⟩|⟨b,_,ha,he⟩
  · exact (old_in ha).2
  · exact (ht (real_arrival (b:=b) ha he)).elim

end Exact
end DirectedSteiner.Reopt
