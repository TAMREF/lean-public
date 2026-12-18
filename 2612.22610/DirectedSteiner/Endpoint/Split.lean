import DirectedSteiner.Endpoint.Piece

/-! A split preserves endpoint coverage and partitions all label occurrences and all original arc occurrences. The first half must reach the attachment of the second. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

namespace Piece
variable {V : Type} {t a b u : Piece V} {v z : V}

structure Split (t : Piece V) (v : V) (a b : Piece V) (z : V) : Prop where
  left : a.fits v
  right : b.fits z
  attach : z ∈ insert v a.points
  points : t.points = a.points ∪ b.points
  size : t.size = a.size + b.size
  count : ∀ x, t.count x = a.count x + b.count x
  load : ∀ x, t.load x = a.load x + b.load x

theorem Split.stem {e : Leg V} (h : t.Split e.dst a b z) (he : e.src = v) :
    (Piece.stem e t).Split v (Piece.stem e a) b z := by
  refine ⟨⟨he,h.left⟩,h.right,mem_insert_of_mem h.attach,?_,?_,h.count,?_⟩
  · rw [Piece.points,Piece.points,h.points,insert_union]
  · rw [Piece.size,Piece.size,h.size]; omega
  · intro x
    rw [Piece.load,Piece.load,h.load,add_assoc]

theorem Split.pair (h : t.Split v a b z) (hu : u.fits v) :
    (Piece.pair t u).Split v (Piece.pair a u) b z := by
  refine ⟨⟨h.left,hu⟩,h.right,?_,?_,?_,?_,?_⟩
  · exact (insert_subset_insert v (subset_union_left (s₂:=u.points))) h.attach
  · rw [Piece.points,Piece.points,h.points,union_right_comm]
  · rw [Piece.size,Piece.size,h.size]; omega
  · intro x
    rw [Piece.count,Piece.count,h.count]; omega
  · intro x
    rw [Piece.load,Piece.load,h.load]; omega

theorem Split.flip (h : (Piece.pair t u).Split v a b z) :
    (Piece.pair u t).Split v a b z := by
  refine ⟨h.left,h.right,h.attach,?_,?_,?_,?_⟩
  · rw [← h.points,Piece.points,Piece.points,union_comm]
  · rw [← h.size,Piece.size,Piece.size,add_comm]
  · intro x
    rw [← h.count,Piece.count,Piece.count,add_comm]
  · intro x
    rw [← h.load,Piece.load,Piece.load,add_comm]

theorem at_stem {e : Leg V} (h : (stem e t).fits v) :
    (stem e t).Split v (edge e false) t e.dst := by
  refine ⟨h.1,h.2,mem_insert_of_mem (mem_singleton_self _),?_,?_,?_,fun _ => rfl⟩
  · rw [points,points,singleton_union]
  · rw [size,size,add_comm]
  · simp [count]

theorem at_pair (ha : a.fits v) (hb : b.fits v) :
    (pair a b).Split v a b v :=
  ⟨ha,hb,mem_insert_self ..,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem Split.requirements (h : t.Split v a b z) {Y : Finset V} (hy : Y ⊆ insert v t.points) :
    ∃ W ∈ Y.powerset, insert z W ⊆ insert v a.points ∧ Y \ W ⊆ insert z b.points := by
  refine ⟨Y ∩ insert v a.points,mem_powerset.mpr inter_subset_left,
    insert_subset h.attach inter_subset_right,?_⟩
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have h' := hy hx
  rw [h.points,← insert_union] at h'
  exact mem_insert_of_mem ((mem_union.mp h').resolve_left (fun he => hn (mem_inter.mpr ⟨hx,he⟩)))

end Piece
end DirectedSteiner.Rounding.Endpoint
