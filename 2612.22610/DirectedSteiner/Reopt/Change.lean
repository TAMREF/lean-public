import DirectedSteiner.Reopt.Toll

/-! Exact reoptimization instances. The increase is applied only to the arcs of the supplied optimum. The graph, tree and cut certificate do not depend on the chosen increase. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

variable {X A T : Type}

structure Change (X T : Type) [Fintype X] where
  graph : Layered X T
  tree : Finset (X × X)
  unit : ∀ F, graph.cost F = F.card
  degree : ∀ x, graph.degree x ≤ 3
  certificate : Certificate graph tree

namespace Change
variable [Fintype X] (R : Change X T)

def Solution (F : Finset (X × X)) := R.graph.Valid F ∧ R.graph.Spans F
def Value (Γ m : ℕ) := (∃ F, R.Solution F ∧ revised R.tree Γ F = m) ∧
  ∀ F, R.Solution F → m ≤ revised R.tree Γ F

theorem initial : R.graph.Tree R.tree ∧ R.Solution R.tree ∧
    ∀ F, R.Solution F → R.tree.card ≤ F.card :=
  ⟨R.certificate.tree,⟨R.certificate.valid,R.certificate.spans⟩,
    fun _ h => R.certificate.lower h.1 h.2⟩

theorem expensive {Γ : ℕ} (hn : ∀ F, R.Solution F →
    revised R.tree Γ F < Γ*R.tree.card → False) : R.Value Γ (Γ*R.tree.card) :=
  ⟨⟨_,R.initial.2.1,revised_old ..⟩,fun F hF => le_of_not_gt (hn F hF)⟩

theorem strict {Γ : ℕ} {F : Finset (X × X)} {ρ : ℝ}
    (hr : ρ < Γ) (hc : (revised R.tree Γ F:ℝ) ≤ ρ*R.tree.card) (hp : 0 < R.tree.card) :
    revised R.tree Γ F < Γ*R.tree.card := by
  exact_mod_cast hc.trans_lt (mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hp))

end Change

namespace Plan
variable [Fintype X] [Fintype A] {P : Plan X A T}

def Protected.change (h : P.Protected) (K : ℕ) : Change (P.Vertex K) T :=
  ⟨h.graph K,P.original K,h.unit_cost,h.degree K,h.certificate K⟩

theorem Protected.cheap (h : P.Protected) {D : Finset A} (L : P.Lift D) (K : ℕ)
    {Γ : ℕ} (hg : 1 ≤ Γ) :
    (h.change K).Value Γ (P.original K).card := by
  have hf := h.expanded K L.valid
  have hs := h.expand_spans K L.valid L.spans
  have hc := h.certificate K
  refine ⟨⟨P.expand K D,⟨hf,hs⟩,?_⟩,fun _ ht => (hc.lower ht.1 ht.2).trans (nondecrease hg)⟩
  change revised (P.expand K P.supplied) Γ (P.expand K D) = _
  rw [revised_new _ (h.disjoint L.valid L.fresh K)]
  exact le_antisymm (L.size_le h.toColoring K) (hc.lower hf hs)

structure Useful (P : Plan X A T) (Γ : ℕ) (D : Finset A) : Prop where
  valid : P.Valid D
  spans : P.Spans D
  missing : ¬P.supplied ⊆ D
  charge : P.total Γ D ≤ Γ*P.bill P.supplied

theorem Protected.recover (h : P.Protected) {Γ Γₘ : ℕ} (hg : Γ ≤ Γₘ)
    {F : Finset (P.Wire (P.multiplier Γₘ))}
    (hf : (h.change (P.multiplier Γₘ)).Solution F)
    (hc : revised (P.original (P.multiplier Γₘ)) Γ F < Γ*(P.original (P.multiplier Γₘ)).card) :
    P.Useful Γ (P.collapse (P.multiplier Γₘ) F) :=
  ⟨P.collapsed _ _,h.collapse_spans hf.1 hf.2,(h.improve hg hc).1,(h.improve hg hc).2⟩

end Plan
end DirectedSteiner.Reopt
