import DirectedSteiner.Reopt.Cover
import DirectedSteiner.Reopt.Savings

/-! A small set cover can fill every slot. For each element choose just one witnessing slot, and use it in every copy. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Cover
open Frame
variable {I S U : Type} {hit : S → U → Prop}

def Covers (hit : S → U → Prop) (D : Finset S) := ∀ u, ∃ s ∈ D, hit s u

theorem slots (I : Type) [Fintype I] [Nonempty U] {D : Finset S} (hc : Covers hit D)
    (hd : D.card ≤ Fintype.card I) : ∃ f : I → S, ∀ u, ∃ i, hit (f i) u := by
  obtain ⟨s,_,_⟩ := hc (Classical.arbitrary U)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_coe D).trans_le hd)
  refine ⟨Function.extend e Subtype.val (fun _ => s),fun u => ?_⟩
  obtain ⟨t,ht,hu⟩ := hc u
  refine ⟨e ⟨t,ht⟩,?_⟩
  rw [e.injective.extend_apply]
  exact hu

variable (f : I → S) (k : U → I) (hc : ∀ u, hit (f (k u)) u)

def exitFor (hc : ∀ u, hit (f (k u)) u) : Target I U → End I hit
  | .inl j => .inl ⟨(k j.2, f (k j.2), j),hc j.2⟩
  | .inr (i,j) => .inr (i,f i,j)

def fill (hc : ∀ u, hit (f (k u)) u) : (layout I hit).Choice where
  node := map (fun i _ => f i)
  edge := map (fun i _ => f i)
  out := exitFor f k hc
  retract := by intro x; cases x <;> rfl
  head _ := rfl
  tail := by intro x; cases x <;> rfl
  hit := by intro t; cases t <;> rfl
  endpt := by
    rintro (j|⟨i,j⟩)
    · exact ⟨.leaf (k j.2) () j,rfl⟩
    · exact ⟨.leaf i () j,rfl⟩

theorem complete [Fintype I] [Nonempty I] [Fintype U] [Nonempty U]
    (hit : S → U → Prop) {D : Finset S} (hh : Covers hit D) (hs : D.card ≤ Fintype.card I) :
    ∃ F, (layout I hit).plan.Lift F := by
  obtain ⟨g,hg⟩ := slots I hh hs
  choose j hj using hg
  exact ⟨_,(fill g j hj).lift (laws I hit)⟩


end Cover
end DirectedSteiner.Reopt
