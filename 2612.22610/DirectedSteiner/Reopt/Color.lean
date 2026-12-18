import DirectedSteiner.Reopt.Collapse

/-! Color a physical arc by its image in the supplied tree at the same time. The color is independent of which transition uses the arc. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] {P : Plan X A T} {K : ℕ}
  {e f : A} {i j : ℕ}

theorem lane_eq (P : Plan X A T) (h : P.lane e = P.lane f) :
    P.outward e = P.outward f := by rw [outward,outward,h]

theorem lane_pos (P : Plan X A T) {i : ℕ} (hi : i+1 ≤ P.outward e) : P.lane e ≠ none :=
  fun hx => (Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) hi)) ((P.out_zero e).mpr hx)

def Maps (P : Plan X A T) (K : ℕ) (w a : P.Wire K) :=
  ∃ e, P.active e ∧ ∃ i, i < P.len K e ∧ P.wire K e i = w ∧ P.wire K (P.project e) i = a

variable {u w a b : P.Wire K}

namespace Coloring
variable (h : P.Coloring)

include h in
theorem duration (K : ℕ) (he : P.active e) :
    P.len K (P.project e) = P.len K e := congrArg (P.duration K) (h.level e he)

include h in
theorem preserve (he : P.active e) (hf : P.active f) (hi : i < P.len K e) (hj : j < P.len K f)
    (hw : P.wire K e i = P.wire K f j) : P.wire K (P.project e) i = P.wire K (P.project f) j := by
  obtain ⟨_,rfl,hx⟩ := h.same_wire he hf hi hj hw
  by_cases hn : P.project e = P.project f
  · rw [hn]
  rcases hx with rfl|hb|hb
  · exact (hn rfl).elim
  · obtain ⟨hs,hl,hr⟩ := h.fork _ _ he hf hb.1 (P.lane_pos hb.2.1) (P.lane_pos hb.2.2) hn
    exact Before.wire (i:=i) ⟨hs,(P.lane_eq hl).symm ▸ hb.2.1,(P.lane_eq hr).symm ▸ hb.2.2⟩ K
  · exact (hn (h.arrived e f he hf hb.1)).elim

include h in
theorem single (ha : P.Maps K w a) (hb : P.Maps K w b) : a = b := by
  obtain ⟨e,he,i,hi,rfl,rfl⟩ := ha
  obtain ⟨f,hf,j,hj,hw,rfl⟩ := hb
  exact h.preserve he hf hi hj hw.symm

include h in
theorem onto {D : Finset A} (hd : P.Valid D) (hw : w ∈ P.expand K D) :
    ∃ a ∈ P.expand K P.supplied, P.Maps K w a := by
  obtain ⟨e,he,hw⟩ := mem_biUnion.mp hw
  obtain ⟨i,hi,rfl⟩ := (P.in_path K).mp hw
  have hm := hd e he
  refine ⟨_,mem_biUnion.mpr ⟨P.project e,P.in_supplied.mpr (h.maps _ hm),
    (P.in_path K).mpr ⟨i,?_,rfl⟩⟩,⟨e,hm,i,hi,rfl,rfl⟩⟩
  rwa [h.duration K hm]

include h in
theorem fixed {K : ℕ} {w : P.Wire K} (hw : w ∈ P.expand K P.supplied) : P.Maps K w w := by
  obtain ⟨e,he,hw⟩ := mem_biUnion.mp hw
  obtain ⟨i,hi,rfl⟩ := (P.in_path K).mp hw
  obtain ⟨ha,ho⟩ := P.in_supplied.mp he
  exact ⟨e,ha,i,hi,rfl,by rw [h.fixes e ha ho]⟩

include h in
theorem apart (he : P.active e) (ho : P.old e) (hf : P.active f) (hn : ¬P.old f) (K : ℕ) :
    Disjoint (P.path K e) (P.path K f) := by
  apply disjoint_left.mpr
  intro w hw hw'
  obtain ⟨i,hi,rfl⟩ := (P.in_path K).mp hw
  obtain ⟨j,hj,hx⟩ := (P.in_path K).mp hw'
  have hsep := h.separate e f he hf ho hn
  rcases (h.same_wire he hf hi hj hx.symm).2.2 with hh|ha|ha
  · exact hn (hh ▸ ho)
  · exact P.lane_pos ha.2.1 (hsep.1 ha.1)
  · have hz : P.inward e = 0 := ite_eq_left ⟨ho,hsep.2 ha.1⟩
    have := ha.2.1
    omega

include h in
theorem disjoint {D : Finset A} (hd : P.Valid D) (hn : ∀ e ∈ D, ¬P.old e) (K : ℕ) :
    Disjoint (P.expand K P.supplied) (P.expand K D) := by
  apply disjoint_left.mpr
  intro w hw hw'
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hw
  obtain ⟨f,hf,hy⟩ := mem_biUnion.mp hw'
  obtain ⟨ha,ho⟩ := P.in_supplied.mp he
  exact disjoint_left.mp (h.apart ha ho (hd f hf) (hn f hf) K) hx hy

end Coloring
end Plan
end DirectedSteiner.Reopt
