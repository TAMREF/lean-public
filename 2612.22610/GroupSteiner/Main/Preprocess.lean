import GroupSteiner.CompressedTour
import GroupSteiner.Main.Budget

/-! Feasibility and the all-free case. Empty groups, isolated roots
and components containing several members of the same group require
no separate convention. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] [DecidableEq G]
    (N : Network V E G)

def available := N.component.biUnion N.groups
def pending := univ \ N.serve N.origin

theorem feasible_test : N.available = univ ↔ ∃ S, N.Feasible S := by
  constructor
  · intro ha
    refine ⟨N.span univ,(N.span_spec _).1,N.span_covers univ ?_⟩
    intro i hi
    obtain ⟨u,hu,hg⟩ := mem_biUnion.mp (show i ∈ N.available by rwa [ha])
    exact ⟨u,N.mem_component.mp hu,hg⟩
  · rintro ⟨S,_,h⟩
    apply eq_univ_of_forall
    intro i
    obtain ⟨u,hu,hg⟩ := h i (mem_univ _)
    exact mem_biUnion.mpr ⟨u,N.mem_component.mpr (hu.mono (subset_univ _)),hg⟩

omit [Fintype G] in
theorem free_covers : N.Covers N.free (N.serve N.origin) := by
  intro i hi
  obtain ⟨v,hv,hg⟩ := N.serve_lift hi
  exact ⟨v,(show N.Reach N.free N.root N.origin.val from ⟨_,N.origin_path⟩).trans hv,hg⟩

omit [Fintype G] [DecidableEq G] [Fintype V] in
theorem free_zero {u v : V} {c : ℕ} (p : N.Hike N.free u v c) : c = 0 := by
  induction p with
  | idle => rfl
  | edge he _ => exact (mem_filter.mp he).2
  | join _ _ h k => rw [h,k,add_zero]

theorem pending_low {S : Finset E} (hf : N.Feasible S) (h : N.pending.Nonempty) :
    N.low ≤ N.bill S := by
  by_contra! hh
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,hr,hg⟩ := hf.2 i (mem_univ _)
  obtain ⟨m,p⟩ := hr.mono (N.bill_free hh)
  have hz := N.free_zero p
  subst m
  apply (mem_sdiff.mp hi).2
  have h₁ := N.origin_path.symm.join p
  exact mem_biUnion.mpr ⟨v,N.mem_cluster.mpr (h₁.mono (subset_univ _)),hg⟩

theorem finish_tree {T : Finset E} (h : N.Covers T N.pending) :
    N.Feasible (N.span (N.free ∪ T)) ∧ N.bill (N.span (N.free ∪ T)) ≤ N.bill T := by
  have hs := N.span_spec (N.free ∪ T)
  have hm := N.bill_union N.free T
  rw [N.free_bill,zero_add] at hm
  refine ⟨⟨hs.1,N.span_covers _ ((N.free_covers.union h).mono Subset.rfl ?_)⟩,
    hs.2.2.1.trans hm⟩
  intro i hi
  by_cases he : i ∈ N.serve N.origin
  · exact mem_union_left _ he
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,he⟩)

theorem zero_case (h : N.pending = ∅) :
    N.Feasible (N.span N.free) ∧ N.bill (N.span N.free) = 0 := by
  have hc : N.Covers ∅ N.pending := by simp [h,Covers]
  simpa [bill] using N.finish_tree hc

end GroupSteiner.Network
