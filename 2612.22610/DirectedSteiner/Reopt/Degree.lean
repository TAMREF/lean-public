import DirectedSteiner.Reopt.Lanes
import DirectedSteiner.Reopt.Physical

/-! At most one ordinary outgoing, one ordinary incoming and one exceptional wire are incident to any physical vertex. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T) (K : ℕ)

def exitsAt (x : P.Vertex K) (b : Prop) (w : P.Wire K) :=
  ∃ e, P.active e ∧ ∃ i, i < P.len K e ∧ w = P.wire K e i ∧ P.point K e i = x ∧
    (i = P.outward e ↔ b)

def entersAt (x : P.Vertex K) (b : Prop) (w : P.Wire K) :=
  ∃ e, P.active e ∧ ∃ i, i < P.len K e ∧ w = P.wire K e i ∧ P.point K e (i+1) = x ∧
    (i+1+P.inward e = P.len K e ↔ b)

variable {P K} {x : P.Vertex K} {b : Prop} {w u : P.Wire K}

namespace Ordered
variable (h : P.Ordered)
include h in
theorem exits_eq (hw : P.exitsAt K x b w) (hu : P.exitsAt K x b u) : w = u := by
  obtain ⟨e,he,i,hi,rfl,hx,ha⟩ := hw
  obtain ⟨f,hf,j,hj,rfl,hy,hb⟩ := hu
  exact h.outgoing he hf hi hj (hx.trans hy.symm) (ha.trans hb.symm)

include h in
theorem enters_eq (hw : P.entersAt K x b w) (hu : P.entersAt K x b u) : w = u := by
  obtain ⟨e,he,i,hi,rfl,hx,ha⟩ := hw
  obtain ⟨f,hf,j,hj,rfl,hy,hb⟩ := hu
  exact h.incoming he hf hi hj (hx.trans hy.symm) (ha.trans hb.symm)

include h in
theorem exclusive (hw : P.exitsAt K x True w) (hu : P.entersAt K x True u) : False := by
  obtain ⟨e,he,i,_,_,hx,ha⟩ := hw
  obtain ⟨f,hf,j,hj,_,hy,hb⟩ := hu
  exact h.distinct he hf hj (ha.mpr trivial) (hb.mpr trivial) (hx.trans hy.symm)

variable [Fintype X]
theorem degree (K : ℕ) (x : P.Vertex K) : (h.graph K).degree x ≤ 3 := by
  let S := ((h.graph K).arcs.filter (fun e => e.1 = x ∨ e.2 = x))
  let A := P.exitsAt K x False
  let B := P.entersAt K x False
  let C (w : P.Wire K) := P.exitsAt K x True w ∨ P.entersAt K x True w
  have leA : (S.filter A).card ≤ 1 :=
    card_le_one.mpr (fun _ ha _ hb => h.exits_eq (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have leB : (S.filter B).card ≤ 1 :=
    card_le_one.mpr (fun _ ha _ hb => h.enters_eq (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have leC : (S.filter C).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    rcases (mem_filter.mp ha).2 with h₁|h₁ <;> rcases (mem_filter.mp hb).2 with h₂|h₂
    · exact h.exits_eq h₁ h₂
    · exact (h.exclusive h₁ h₂).elim
    · exact (h.exclusive h₂ h₁).elim
    · exact h.enters_eq h₁ h₂
  have sub : S ⊆ (S.filter A ∪ S.filter B) ∪ S.filter C := by
    rintro ⟨a,b⟩ hab
    obtain ⟨hv,hx⟩ := mem_filter.mp hab
    obtain ⟨e,he,hw⟩ := (h.graph K).mem_arcs.mp hv
    obtain ⟨i,hi,hh⟩ := (P.in_path K).mp hw
    have cover : A (a,b) ∨ B (a,b) ∨ C (a,b) := by
      rcases hx with hx|hx
      · have ha := (Prod.mk.inj hh).1.trans hx
        by_cases hm : i = P.outward e
        · exact .inr (.inr (.inl ⟨e,he,i,hi,hh.symm,ha,iff_true_intro hm⟩))
        · exact .inl ⟨e,he,i,hi,hh.symm,ha,iff_false_intro hm⟩
      · have ha := (Prod.mk.inj hh).2.trans hx
        by_cases hm : i+1+P.inward e = P.len K e
        · exact .inr (.inr (.inr ⟨e,he,i,hi,hh.symm,ha,iff_true_intro hm⟩))
        · exact .inr (.inl ⟨e,he,i,hi,hh.symm,ha,iff_false_intro hm⟩)
    simpa only [mem_union,mem_filter,hab,true_and,or_assoc] using cover
  have he : (h.graph K).degree x = S.card := by
    unfold Layered.degree
    apply congrArg Finset.card
    ext e
    simp only [S,mem_filter]
  rw [he]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add leA leB)) leC))

end Ordered
end Plan
end DirectedSteiner.Reopt
