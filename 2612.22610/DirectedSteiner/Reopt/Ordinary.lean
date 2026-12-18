import DirectedSteiner.Reopt.Supply
import DirectedSteiner.Reopt.Invoice

/-! Retain exactly the bought decisions in the ordinary graph. All zero-price encoding and test arcs may be added for free, including those from unreachable vertices. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}
variable [Fintype W] [Fintype C]
variable [Fintype Z] [∀ i, Fintype (V i)]

variable {D : Finset (EdgeID P)} {A : Finset (Edge V Z W C)}

def allowedArc (D : Finset (EdgeID P)) (x y : Node V Z W C) :=
  (∃ d, purchase P d ∈ D ∧ (x,y) = paid d) ∨
  (∃ d a, a ∈ P.codes d.1 d.2.2 ∧ x = decideAt d ∧ y = next d a) ∨
  (∃ z c b, b ∈ P.answers c ∧ x = finalAt z ∧ y = target (c,P.output c b z))

def ordinaryArcs (D : Finset (EdgeID P)) : Finset (Edge V Z W C) :=
  univ.filter fun e => allowedArc D e.1 e.2

@[simp] theorem in_ordinary {x y} :
    (x,y) ∈ ordinaryArcs D ↔ allowedArc D x y := by simp [ordinaryArcs]

theorem valid (D : Finset (EdgeID P)) : P.graph.Valid (ordinaryArcs D) := by
  intro x y he
  rcases in_ordinary.mp he with ⟨d,_,hh⟩|hh|hh
  · exact Or.inl ⟨d,hh⟩
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr (Or.inl hh))

theorem purchased {d : Decision V Z} (he : paid d ∈ ordinaryArcs D) :
    purchase P d ∈ D := by
  rcases in_ordinary.mp he with ⟨e,hh,he⟩|⟨_,_,_,hx,_⟩|⟨_,_,_,_,_,hy⟩
  · exact (paid_inj he : d = e).symm ▸ hh
  · cases hx
  · cases hy

theorem no_private (hh : 0 < h) (hs : A ⊆ ordinaryArcs D) : backups A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  rcases in_ordinary.mp (hs (mem_backups.mp ht)) with
    ⟨d,_,hd⟩|⟨_,_,_,hx,_⟩|⟨_,_,_,_,_,hy⟩
  · exact different hd.symm
  · cases hx
  · change pipe t (0+1) = target _ at hy
    rw [pipe] at hy
    rw [dite_eq_left (by omega)] at hy
    cases hy

theorem charge (U : Reader P) (hs : A ⊆ ordinaryArcs D) :
    ordinary A ≤ (layout U).plan.bill ((layout U).plan.fresh D) := by
  have hh := (layout U).plan.lower_list (D:=(layout U).plan.fresh D)
    (decisions A) (purchase P) purchase_inj
    (fun d hd => mem_filter.mpr ⟨purchased (hs (mem_decisions.mp hd)),Bool.false_ne_true⟩)
  simpa only [ordinary,purchase_cost] using hh

end Exact
end DirectedSteiner.Reopt
