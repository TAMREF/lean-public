import DirectedSteiner.Reopt.FrameProof

/-! A consistent choice of a main state over every supplied state and one last connection per terminal uses exactly the supplied number of wires. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Frame
variable {X Y A T B : Type} {R : Frame X Y A T B} (H : R.Laws)

structure Choice (R : Frame X Y A T B) where
  node : X → Y
  edge : X → A
  out : T → B
  retract : ∀ x, R.showAt (node x) = x
  head : ∀ x, R.dest (edge x) = node x
  tail : ∀ x, R.source (edge x) = (R.prev x).map node
  hit : ∀ t, R.label (out t) = t
  endpt : ∀ t, ∃ x, R.port (out t) = node x

namespace Choice
variable (S : R.Choice)

def move : X ⊕ T → Move X A T B
  | .inl x => takeArc (S.edge x)
  | .inr t => finish (S.out t)

theorem projected (u : X ⊕ T) : R.project (S.move u) = .inl u := by
  cases u <;> simp [move,takeArc,finish,project,imageOf,S.head,S.retract,S.hit,stock,close]

def push : Point X Y T → Point X Y T
  | .inl z => after (z.map (Sum.elim S.node id))
  | .inr t => .inr t

@[simp] theorem push_before (x : Option X) : S.push (before x) = after (x.map S.node) := by
  cases x <;> rfl

include H in
theorem source_eq (u : X ⊕ T) (hl : R.lane (.inl u) ≠ none) :
    R.src (S.move u) = S.push (R.src (.inl u)) := by
  cases u with
  | inl x => simp only [move,takeArc,src,S.tail,push_before]
  | inr t =>
    have ht : ¬R.real t := fun h => hl (ite_eq_left h)
    obtain ⟨x,hx⟩ := S.endpt t
    have ha := H.aux (S.out t) (by rwa [S.hit])
    rw [S.hit,hx,S.retract] at ha
    simp only [move,finish,src,hx,ha,push_before,Option.map_some]

variable [Fintype X] [Fintype T]
def chosen := univ.image S.move

theorem step_mem (x : X) : takeArc (S.edge x) ∈ S.chosen :=
  mem_image.mpr ⟨Sum.inl x,mem_univ _,rfl⟩

theorem end_mem (t : T) : finish (S.out t) ∈ S.chosen :=
  mem_image.mpr ⟨Sum.inr t,mem_univ _,rfl⟩

include H
theorem reaches (x : Option X) :
    R.plan.Arrive S.chosen (after (x.map S.node)) := by
  apply H.by_depth (fun z => R.plan.Arrive S.chosen (after (z.map S.node))) .root _ x
  intro z ha
  have hb : R.plan.Arrive S.chosen (after (R.source (S.edge z))) := by rwa [S.tail]
  have hc : R.plan.Arrive S.chosen (after (some (R.dest (S.edge z)))) :=
    .step hb (S.step_mem z)
  rwa [S.head] at hc

theorem lift : R.plan.Lift S.chosen where
  valid := fun _ _ => trivial
  spans := by
    intro t
    obtain ⟨x,hx⟩ := S.endpt t
    have ha : R.plan.Arrive S.chosen (after (some (R.port (S.out t)))) := by
      rw [hx]
      exact S.reaches H (some x)
    have hb : R.plan.Arrive S.chosen (R.plan.term (R.label (S.out t))) :=
      .step ha (S.end_mem t)
    rwa [S.hit] at hb
  fresh := by
    intro e he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    cases u <;> exact Bool.false_ne_true
  inj := by
    intro e he f hf hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    obtain ⟨v,_,rfl⟩ := mem_image.mp hf
    change R.project _ = R.project _ at hn
    rw [S.projected,S.projected] at hn
    exact congrArg S.move (Sum.inl.inj hn)
  fork := by
    intro e he f hf hn hs hl hr
    refine ⟨?_,(H.same_lane e f hn hs).symm,(H.same_lane f e (Ne.symm hn) hs.symm).symm⟩
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    obtain ⟨v,_,rfl⟩ := mem_image.mp hf
    simp only [plan,S.projected] at hs hl hr ⊢
    rw [S.source_eq H u hl,S.source_eq H v hr,hs]

end Choice

end Frame
end DirectedSteiner.Reopt
