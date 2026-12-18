import DirectedSteiner.Reopt.Color
import DirectedSteiner.Reopt.Certificate
import DirectedSteiner.Reopt.Degree

/-! Lift the logical projection to the physical graph. Deleting a color prevents a chosen terminal from being reached, even along another routing path. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T) (K : ℕ)

def original := P.expand K P.supplied

variable {P K} {D : Finset A} {e f : A} {i j : ℕ}

theorem Lift.reflect (h : P.Coloring) (L : P.Lift D) (he : e ∈ D) (hf : f ∈ D)
    (hi : i < P.len K e) (hj : j < P.len K f)
    (hw : P.wire K (P.project e) i = P.wire K (P.project f) j) : P.wire K e i = P.wire K f j := by
  have he' := L.valid _ he
  have hf' := L.valid _ hf
  obtain ⟨h₁,h₂⟩ := h.maps e he'
  obtain ⟨h₃,h₄⟩ := h.maps f hf'
  obtain ⟨_,rfl,hx⟩ := h.same_wire h₁ h₃ ((h.duration K he').symm ▸ hi)
    ((h.duration K hf').symm ▸ hj) hw
  by_cases hn : P.project e = P.project f
  · rw [L.inj _ he _ hf hn]
  rcases hx with hh|ha|ha
  · exact (hn hh).elim
  · obtain ⟨hs,hl,hr⟩ := L.fork e he f hf hn ha.1 (P.lane_pos ha.2.1) (P.lane_pos ha.2.2)
    exact Before.wire (i:=i) ⟨hs,(P.lane_eq hl).symm ▸ ha.2.1,(P.lane_eq hr).symm ▸ ha.2.2⟩ K
  · have heq := h.arrived _ _ h₁ h₃ ha.1
    rw [h.fixes _ h₁ h₂,h.fixes _ h₃ h₄] at heq
    exact (hn heq).elim

theorem Lift.size_le (h : P.Coloring) (L : P.Lift D) (K : ℕ) :
    (P.expand K D).card ≤ (P.original K).card := by
  by_cases hD : D.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hD,expand]
  let : Nonempty A := ⟨hD.choose⟩
  choose! e he hi using fun w hw => mem_biUnion.mp (show w ∈ P.expand K D from hw)
  choose! t ht hw using fun w h' => (P.in_path K).mp (hi w h')
  let mark (w : P.Wire K) := P.wire K (P.project (e w)) (t w)
  apply card_le_card_of_injOn mark
  · intro w h'
    have ha := L.valid _ (he w h')
    exact mem_biUnion.mpr ⟨_,P.in_supplied.mpr (h.maps _ ha),
      (P.in_path K).mpr ⟨_,(h.duration K ha).symm ▸ ht w h',rfl⟩⟩
  · intro u hu v hv heq
    exact (hw u hu).symm.trans ((L.reflect h (he _ hu) (he _ hv) (ht _ hu)
      (ht _ hv) heq).trans (hw v hv))

variable [Fintype X]

def Protected.certificate (h : P.Protected) (K : ℕ) :
    Certificate (h.graph K) (P.original K) where
  valid := h.expanded K P.valid
  spans := h.expand_spans K P.valid h.spans
  block a := (h.graph K).arcs.filter (fun w => P.Maps K w a)
  subset _ _ := filter_subset ..
  apart := by
    intro a _ b _ hn
    exact disjoint_left.mpr fun _ ha hb =>
      hn (h.single (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  test := by
    intro a ha
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp ha
    obtain ⟨i,hi,rfl⟩ := (P.in_path K).mp hp
    obtain ⟨t,ht⟩ := h.cut e he
    refine ⟨t,fun hr => ?_⟩
    let F := (h.graph K).arcs \ (h.graph K).arcs.filter (fun w => P.Maps K w (P.wire K e i))
    have hf : (h.graph K).Valid F := (h.graph K).valid_iff.mpr sdiff_subset
    have hh : Reach (h.graph K).root F ((h.graph K).term t) := by
      exact hr.mono (by intro w hw; simpa only [F,mem_sdiff,mem_filter] using hw)
    have hs := h.projects hf (x:=P.term t) hh
    obtain ⟨f,hm,heq⟩ := ht _ (P.collapsed K F) hs
    obtain ⟨hv,hsub⟩ := (P.in_collapse K).mp hm
    have hi' : i < P.len K f := by rw [← h.duration K hv,heq]; exact hi
    have hw := hsub ((P.in_path K).mpr ⟨i,hi',rfl⟩)
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hw
    exact hn (mem_filter.mpr ⟨hu,f,hv,i,hi',rfl,by rw [heq]⟩)

end Plan
end DirectedSteiner.Reopt
