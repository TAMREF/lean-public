import DirectedSteiner.Reopt.Frame

/-! The outgoing choice slots of a unary transition may depend on the actual choice. At a split, the projected child determines the slot. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Frame
variable {X Y A T B : Type} {R : Frame X Y A T B} (H : R.Laws)

include H

theorem Laws.low (x : X) : R.time (R.prev x) < R.depth :=
  lt_of_lt_of_le (by rw [H.up x]; omega) (H.last x)

theorem Laws.no_child (x : X) (t : T) : R.prev x ≠ some (R.post t) := by
  intro he
  have hh := H.low x
  rw [he,time_some,H.endpt] at hh
  exact hh.false

theorem Laws.no_start (a : A) (b : B) : R.source a ≠ some (R.port b) := by
  intro he
  have hh := H.low (R.imageOf a)
  rw [H.step,he,Option.map_some,time_some,H.final] at hh
  exact hh.false

theorem Laws.exits' (e f : Move X A T B) (hs : R.src e = R.src f)
    (hl : R.lane e = R.lane f) : e = f := by
  rcases e with (x|t)|(a|b) <;> rcases f with (y|u)|(d|c) <;>
    simp only [src,before_eq,after_eq,cross,Option.some.injEq] at hs <;>
    simp only [lane] at hl <;> try simp only [Sum.inl.injEq,Sum.inr.injEq]
  · rw [hs] at hl
    split at hl
    · rename_i h
      exact H.entry x y (hs.trans h) h
    · exact Sum.inl.inj (Sum.inl.inj (Option.some.inj hl))
  · exact (H.no_child x u hs).elim
  · rw [ite_eq_left hs.1] at hl
    split at hl <;> contradiction
  · exact (Option.some_ne_none _ hs.2).elim
  · exact (H.no_child y t hs.symm).elim
  · split at hl <;> split at hl
    · exact H.privateReal t u (by assumption) (by assumption) hs
    · contradiction
    · contradiction
    · exact Sum.inr.inj (Sum.inl.inj (Option.some.inj hl))
  · exact (Option.some_ne_none _ hs.1).elim
  · exact (Option.some_ne_none _ hs.1).elim
  · obtain ⟨hy,_⟩ := cross.mp hs.symm
    rw [ite_eq_left hy] at hl
    split at hl <;> contradiction
  · exact (Option.some_ne_none _ (cross.mp hs.symm).1).elim
  · split at hl <;> split at hl
    · exact Sum.inl.inj (Sum.inr.inj (Option.some.inj hl))
    · cases Option.some.inj hl
    · cases Option.some.inj hl
    · exact H.distinct a d hs (by assumption)
        (Sum.inl.inj (Sum.inl.inj (Option.some.inj hl)))
  · exact (H.no_start a c hs).elim
  · exact (Option.some_ne_none _ (cross.mp hs.symm).2).elim
  · exact (Option.some_ne_none _ (cross.mp hs.symm).2).elim
  · exact (H.no_start d b hs.symm).elim
  · apply H.exits b c hs
    split at hl <;> split at hl
    · exact Or.inr ⟨by assumption,by assumption⟩
    · contradiction
    · contradiction
    · exact Or.inl (Sum.inr.inj (Sum.inl.inj (Option.some.inj hl)))

theorem Laws.ordered : R.plan.Ordered where
  start := rfl
  last := by
    rintro (_|_)
    · rename_i x
      change R.time _ ≤ R.depth+1
      cases x with
      | none => exact Nat.zero_le _
      | some y => exact (H.last _).trans (Nat.le_succ _)
    · exact le_rfl
  endpt _ := rfl
  step := by
    intro e _
    change R.rank (R.dst e) = R.rank (R.src e)+1
    rcases e with (x|t)|(a|b)
    · simpa only [dst,src,rank_before,time_some] using H.up x
    · change R.depth+1 = R.level (R.post t)+1
      rw [H.endpt]
    · suffices R.level (R.imageOf a) = R.time ((R.source a).map R.showAt)+1 by
        rwa [dst,src,rank_after,rank_after]
      rw [H.up,H.step]
    · change R.depth+1 = R.level (R.showAt (R.port b))+1
      rw [H.final]
  exits := fun e f _ _ => H.exits' e f
  final := by
    rintro (e|e) (f|f) _ _ ho hn _ he <;> simp only [plan,Sum.isLeft_inr, Bool.false_eq_true] at ho hn
    rcases e with x|t <;> rcases f with y|u <;> simp [plan,dst,before] at he ⊢ <;> exact he

end Frame
end DirectedSteiner.Reopt
