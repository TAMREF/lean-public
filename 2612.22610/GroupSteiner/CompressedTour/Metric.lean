import GroupSteiner.CompressedTour.Zero
import GroupSteiner.CompressedTour.Representation

/-! The finite shortest-path metric on canonical zero-component
representatives. A link retains the edge set from the shortest-path table. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network
open Tour

variable {V E G : Type} [Fintype V] [Fintype E] (N : Network V E G)
    {u v : V} {e : E}

theorem entry_symm (a b : N.Vertex) :
    (N.entry a.val b.val).1 = (N.entry b.val a.val).1 :=
  le_antisymm (N.entry_le (N.entry_path (N.pair b a)).symm)
    (N.entry_le (N.entry_path (N.pair a b)).symm)

def metric : Space N.Vertex where
  dist a b := (N.entry a.val b.val).1
  nonneg := by intros; positivity
  self a := by
    have h := Nat.eq_zero_of_le_zero (N.entry_le (Hike.idle (N:=N) (S:=univ) a.val))
    rw [h,Nat.cast_zero]
  symm a b := by rw [N.entry_symm a b]
  tri a b c := by
    exact_mod_cast N.entry_le ((N.entry_path (N.pair a b)).join (N.entry_path (N.pair b c)))
  sep := by
    intro a b he
    have hz : (N.entry a.val b.val).1 = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast he)
    have hp := N.entry_path (N.pair a b)
    rw [hz] at hp
    exact Subtype.ext ((N.fixed a).symm.trans ((N.rep_eq hp).trans (N.fixed b)))

def linkEdges (a b : N.Vertex) := (N.entry a.val b.val).2

theorem link_ok (a b : N.Vertex) :
    N.Reach (N.linkEdges a b) a.val b.val ∧
      (N.bill (N.linkEdges a b):ℝ) ≤ N.metric.dist a b := by
  have h := N.valid_matrix _ _ _ (N.entry_mem (N.pair a b))
  exact ⟨⟨_,h.1⟩,Nat.cast_le.mpr h.2⟩

theorem edge_metric (hu : N.Reach univ N.root u) (hv : N.Reach univ N.root v)
    (h : N.Joins e u v) : N.metric.dist (N.project u) (N.project v) ≤ N.price e := by
  have hp : N.Hike univ (N.project u).val (N.project v).val (N.price e) := by
    simpa using ((N.project_path hu).symm.join (.edge (mem_univ _) h)).join (N.project_path hv)
  exact Nat.cast_le.mpr (N.entry_le hp)

variable [DecidableEq G]

def serve (a : N.Vertex) := (N.cluster a.val).biUnion N.groups

theorem serve_project (h : N.Reach univ N.root v) : N.groups v ⊆ N.serve (N.project v) :=
  fun _ hi => mem_biUnion.mpr ⟨v,N.mem_cluster.mpr (N.project_path h).symm,hi⟩

theorem serve_lift {p : N.Vertex} {i : G} (h : i ∈ N.serve p) :
    ∃ v, N.Reach N.free p.val v ∧ i ∈ N.groups v := by
  obtain ⟨v,hv,hi⟩ := mem_biUnion.mp h
  exact ⟨v,⟨0,N.free_restrict (N.mem_cluster.mp hv) rfl⟩,hi⟩

end GroupSteiner.Network
