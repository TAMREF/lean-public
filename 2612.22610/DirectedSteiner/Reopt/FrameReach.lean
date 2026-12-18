import DirectedSteiner.Reopt.Frame

/-! Last arcs in the two branches. These decompositions apply even when the subgraph is not pruned. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt


theorem Plan.Arrive.last {X A T : Type} {P : Plan X A T} {D : Finset A} {v : X}
    (h : P.Arrive D v) (hne : v ≠ P.root) :
    ∃ e ∈ D, P.Arrive D (P.src e) ∧ P.dst e = v := by
  cases h with
  | root => exact (hne rfl).elim
  | step ha he => exact ⟨_,he,ha,rfl⟩

namespace Frame
variable {X Y A T B : Type} {R : Frame X Y A T B} (H : R.Laws)

variable {D : Finset (Move X A T B)}

theorem old_in {x : X} (ha : R.plan.Arrive D (before (some x))) :
    stock x ∈ D ∧ R.plan.Arrive D (before (R.prev x)) := by
  obtain ⟨e,he,hr,hx⟩ := ha.last (by simp [plan,before])
  rcases e with (z|t)|(a|b) <;> simp [plan,dst,before,after] at hx
  subst z
  exact ⟨he,hr⟩

theorem new_in {y : Y} (ha : R.plan.Arrive D (after (some y))) :
    ∃ a, takeArc a ∈ D ∧ R.plan.Arrive D (after (R.source a)) ∧ R.dest a = y := by
  obtain ⟨e,he,hr,hx⟩ := ha.last (by simp [plan,after])
  rcases e with (z|t)|(a|b) <;> simp [plan,dst,before,after] at hx
  exact ⟨a,he,hr,hx⟩

theorem terminal_in {t : T} (ha : R.plan.Arrive D (R.plan.term t)) :
    (close t ∈ D ∧ R.plan.Arrive D (before (some (R.post t)))) ∨
    ∃ b, finish b ∈ D ∧ R.plan.Arrive D (after (some (R.port b))) ∧ R.label b = t := by
  obtain ⟨e,he,hr,hx⟩ := ha.last (by simp [plan])
  rcases e with (z|u)|(a|b) <;> simp [plan,dst,before,after] at hx
  · subst u
    exact Or.inl ⟨he,hr⟩
  · exact Or.inr ⟨b,he,hr,hx⟩

def Visits (R : Frame X Y A T B) (D : Finset (Move X A T B)) (x : X) :=
  R.plan.Arrive D (before (some x)) ∨
  ∃ y, R.plan.Arrive D (after (some y)) ∧ R.showAt y = x

theorem Visits.hit {x : X} (ha : R.Visits D x) : ∃ e ∈ D, R.project e = stock x := by
  rcases ha with hh|⟨y,hy,rfl⟩
  · exact ⟨_,(old_in hh).1,rfl⟩
  · obtain ⟨a,he,_,rfl⟩ := new_in hy
    exact ⟨_,he,rfl⟩

include H
theorem Laws.upstream {x z : X} (hp : R.prev z = some x) (hv : R.Visits D z) :
    R.Visits D x := by
  rcases hv with hh|⟨y,hy,rfl⟩
  · exact Or.inl (hp ▸ (old_in hh).2)
  · obtain ⟨a,_,hr,rfl⟩ := new_in hy
    have he := (H.step a).symm.trans hp
    cases hs : R.source a with
    | none => simp [hs] at he
    | some y =>
      rw [hs] at hr he
      exact Or.inr ⟨y,hr,Option.some.inj he⟩

theorem Laws.descendant (x : X) : ∃ t, ∀ D, R.plan.Arrive D (R.plan.term t) → R.Visits D x := by
  suffices ∀ n z, R.depth ≤ R.level z + n →
      ∃ t, ∀ D, R.plan.Arrive D (R.plan.term t) → R.Visits D z from
    this R.depth x (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz
    rcases H.child z with ⟨w,hw⟩|⟨t,ht,rfl⟩
    · have hs := H.up w
      rw [hw,time_some] at hs
      have := H.last w
      obtain ⟨t,hh⟩ := ih (n-1) (by omega) w (by omega)
      exact ⟨t,fun _ ha => H.upstream hw (hh _ ha)⟩
    · refine ⟨t,fun D ha => ?_⟩
      rcases terminal_in ha with ⟨_,hh⟩|⟨b,_,hr,rfl⟩
      · exact Or.inl hh
      · exact Or.inr ⟨_,hr,(H.aux b ht).symm⟩

end Frame
end DirectedSteiner.Reopt
