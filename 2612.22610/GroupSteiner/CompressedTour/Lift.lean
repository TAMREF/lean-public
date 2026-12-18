import GroupSteiner.CompressedTour.Metric
import GroupSteiner.CompressedTour.Spanning

/-! Expand links by table lookup. Including all free edges before pruning
also restores each visited zero-cost component, including the root's. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network
open Tour

variable {V E G : Type} [Fintype V] [Fintype E] [DecidableEq G] (N : Network V E G)

def expand : {u v : N.Vertex} → Route N.Vertex u v → Finset E
  | _, _, .link a b => N.linkEdges a b ∪ N.free
  | _, _, .join p q => expand p ∪ expand q

theorem expand_spec {u v : N.Vertex} (z : Route N.Vertex u v) :
    N.free ⊆ N.expand z ∧ (N.bill (N.expand z):ℝ) ≤ z.cost N.metric ∧
      N.Reach (N.expand z) u.val v.val ∧
      ∀ i ∈ z.report N.serve, ∃ w, N.Reach (N.expand z) u.val w ∧ i ∈ N.groups w := by
  induction z with
  | link a b =>
    rw [expand,Route.cost,Route.report]
    obtain ⟨hr,hp⟩ := N.link_ok a b
    refine ⟨subset_union_right,?_,hr.mono subset_union_left,?_⟩
    · have h := N.bill_union (N.linkEdges a b) N.free
      rw [N.free_bill,add_zero] at h
      exact (Nat.cast_le.mpr h).trans hp
    · intro i hi
      obtain ⟨w,hw,he⟩ := N.serve_lift hi
      exact ⟨w,hw.mono subset_union_right,he⟩
  | join p q ih ik =>
    rw [expand,Route.cost,Route.report]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨_,k₂,k₃,k₄⟩ := ik
    refine ⟨h₁.trans subset_union_left,?_,(h₃.mono subset_union_left).trans
      (k₃.mono subset_union_right),?_⟩
    · apply le_trans _ (add_le_add h₂ k₂)
      exact_mod_cast N.bill_union (N.expand p) (N.expand q)
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨w,hw,he⟩ := h₄ i hi
        exact ⟨w,hw.mono subset_union_left,he⟩
      · obtain ⟨w,hw,he⟩ := k₄ i hi
        exact ⟨w,(h₃.mono subset_union_left).trans (hw.mono subset_union_right),he⟩

theorem lift {r : ℝ} {m : ℕ} {a : Finset G}
    (h : Realizes N.metric N.serve N.origin N.origin r m a) :
    ∃ S : Finset E, N.Covers S a ∧ (N.bill S:ℝ) ≤ r := by
  obtain ⟨z,hz,_,ha⟩ := h
  obtain ⟨hf,hb,_,hg⟩ := N.expand_spec z
  refine ⟨N.expand z,?_,hb.trans hz⟩
  intro i hi
  obtain ⟨w,hw,he⟩ := hg i (ha hi)
  exact ⟨w,(show N.Reach (N.expand z) N.root N.origin.val from
    ⟨0,N.origin_path.mono hf⟩).trans hw,he⟩

end GroupSteiner.Network
