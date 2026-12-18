import DirectedSteiner.Reopt.FrameOrder

/-! Projection commutes with both endpoints except at the last hop to a real terminal. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Frame
variable {X Y A T B : Type} {R : Frame X Y A T B} (H : R.Laws)

def place (R : Frame X Y A T B) : Point X Y T → Point X Y T
  | .inl z => before (z.map (Sum.elim id R.showAt))
  | .inr t => .inr t

@[simp] theorem place_before (R : Frame X Y A T B) (x : Option X) :
    R.place (before x) = before x := by cases x <;> rfl
@[simp] theorem place_after (R : Frame X Y A T B) (y : Option Y) :
    R.place (after y) = before (y.map R.showAt) := by cases y <;> rfl

theorem incoming (R : Frame X Y A T B) (e f : Move X A T B) (he : R.dst e = R.dst f) :
    R.project e = R.project f := by
  rcases e with (x|t)|(a|b) <;> rcases f with (y|u)|(d|c) <;>
    simp [dst,before,after] at he <;> simp [project,imageOf,he]

theorem old_new (R : Frame X Y A T B) (e : X ⊕ T) (f : A ⊕ B) :
    (R.src (.inl e) = R.src (.inr f) → R.lane (.inl e) = none) ∧
    (R.dst (.inl e) = R.dst (.inr f) → R.rank (R.dst (.inl e)) = R.depth+1) := by
  rcases e with x|t <;> rcases f with a|b <;>
    simp only [src,cross] <;> simp [dst,rank,lane,before,after]
  exact fun h _ => h

include H

theorem Laws.left (e : Move X A T B) (hl : R.lane e ≠ none) :
    R.src (R.project e) = R.place (R.src e) := by
  rcases e with (x|t)|(a|b)
  · simp only [project,src,place_before]
  · simp only [project,src,place_before]
  · simp only [project,stock,src,H.step,place_after]
  · have hn : ¬ R.real (R.label b) := fun h => hl (ite_eq_left h)
    exact congrArg (fun x => before (some x)) (H.aux b hn)

theorem Laws.same_lane (e f : Move X A T B) (hn : R.project e ≠ R.project f)
    (hs : R.src (R.project e) = R.src (R.project f)) :
    R.lane (R.project e) = R.lane e := by
  rcases e with d|(a|b)
  · rfl
  · have hh : ∃ x, R.project f = stock x ∧ R.prev (R.imageOf a) = R.prev x := by
      rcases f with (x|t)|(c|b)
      · exact ⟨_,rfl,before_eq.mp hs⟩
      · exact (H.no_child (R.imageOf a) t (before_eq.mp hs)).elim
      · exact ⟨_,rfl,before_eq.mp hs⟩
      · exact (H.no_child (R.imageOf a) (R.label b) (before_eq.mp hs)).elim
    obtain ⟨x,hx,hp⟩ := hh
    have he : R.imageOf a ≠ x := fun he => hn ((congrArg stock he).trans hx.symm)
    have h0 : R.prev (R.imageOf a) ≠ none :=
      fun h => he (H.entry _ _ h (hp.symm.trans h))
    have hu : ¬ R.select (R.imageOf a) := fun h => he (H.unary _ _ h hp)
    simp only [project,stock,lane,ite_eq_right h0,ite_eq_right hu]
  · rfl

theorem Laws.coloring : R.plan.Coloring where
  toOrdered := H.ordered
  maps := by
    rintro (e|a|b) _ <;> exact ⟨trivial,rfl⟩
  fixes := by
    rintro (e|f) _ he
    · rfl
    · cases he
  level := by
    rintro (e|a|b) _
    · rfl
    · change R.rank (before (R.prev (R.imageOf a))) = R.rank (after (R.source a))
      rw [rank_before,rank_after,H.step]
    · exact (H.endpt _).trans (H.final _).symm
  arrived := fun e f _ _ => R.incoming e f
  fork := by
    intro e f _ _ hs he hf hn
    have h : R.src (R.project e) = R.src (R.project f) :=
      (H.left e he).trans ((congrArg R.place hs).trans (H.left f hf).symm)
    exact ⟨h,H.same_lane _ _ hn h,H.same_lane _ _ (Ne.symm hn) h.symm⟩
  separate := by
    rintro (e|e) (f|f) _ _ he hf
    · exact (hf rfl).elim
    · exact R.old_new e f
    · cases he
    · cases he

end Frame
end DirectedSteiner.Reopt
