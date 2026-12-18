import ATSP.Network
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace ATSP

/-- The existence part of the manuscript's bounded circulation black box.
The bounds are integral and finite and the objective may be signed. -/
def BoundedCirculationRounding : Prop :=
  ∀ {V A : Type} [Fintype A] (G : Network V A) (c : A → ℝ)
    (lo hi : A → ℕ) (x : A → ℚ),
    G.Balanced x → (∀ a, (lo a : ℚ) ≤ x a ∧ x a ≤ (hi a : ℚ)) →
    ∃ F : A → ℕ, G.Balanced F ∧ (∀ a, lo a ≤ F a ∧ F a ≤ hi a) ∧
      Network.multisetCost c F ≤ Network.cost c (fun a => x a)

namespace Network

variable {V A : Type} (G : Network V A)

/-- Replace each vertex by an incoming and an outgoing port, connected
by an ordinary directed gate arc. False is the incoming port. -/
def gated : Network (V × Bool) (A ⊕ V) where
  tail
    | .inl a => (G.tail a, true)
    | .inr v => (v, false)
  head
    | .inl a => (G.head a, false)
    | .inr v => (v, true)

section Degrees
variable [Fintype V] [Fintype A] {R : Type*} [AddCommMonoid R]

theorem gated_incoming (x : A ⊕ V → R) (v : V) :
    G.gated.indegree x (v, false) = G.indegree (x ∘ Sum.inl) v := by
  classical
  unfold indegree
  rw [Fintype.sum_sum_type]
  simp [gated, Prod.ext_iff]

theorem gated_leaving (x : A ⊕ V → R) (v : V) :
    G.gated.outdegree x (v, true) = G.outdegree (x ∘ Sum.inl) v := by
  classical
  unfold outdegree
  rw [Fintype.sum_sum_type]
  simp [gated, Prod.ext_iff]

theorem gated_out_gate (x : A ⊕ V → R) (v : V) :
    G.gated.outdegree x (v, false) = x (.inr v) := by
  classical
  unfold outdegree
  rw [Fintype.sum_sum_type]
  simp [gated, Prod.ext_iff]

theorem gated_in_gate (x : A ⊕ V → R) (v : V) :
    G.gated.indegree x (v, true) = x (.inr v) := by
  classical
  unfold indegree
  rw [Fintype.sum_sum_type]
  simp [gated, Prod.ext_iff]

theorem gated_balanced (x : A ⊕ V → R) :
    G.gated.Balanced x ↔ ∀ v,
      G.indegree (x ∘ Sum.inl) v = x (.inr v) ∧ x (.inr v) = G.outdegree (x ∘ Sum.inl) v := by
  constructor
  · intro hx v
    have hi := hx (v, false)
    have ho := hx (v, true)
    rw [G.gated_incoming, G.gated_out_gate] at hi
    rw [G.gated_in_gate, G.gated_leaving] at ho
    exact ⟨hi, ho⟩
  · rintro hx ⟨v, b⟩
    cases b
    · rw [G.gated_incoming, G.gated_out_gate]
      exact (hx v).1
    · rw [G.gated_in_gate, G.gated_leaving]
      exact (hx v).2

end Degrees

/-- Gates impose integral lower and upper throughput bounds while
preserving arc costs. The proof calls the bounded circulation black box
on the explicitly split graph and then projects its result. -/
theorem round_with_gates [Fintype A] [Fintype V] (rounding : BoundedCirculationRounding)
    (c : A → ℝ) (lo hi : A → ℕ) (gateLo gateHi : V → ℕ) (x : A → ℚ)
    (hbal : G.Balanced x)
    (hArc : ∀ a, (lo a : ℚ) ≤ x a ∧ x a ≤ (hi a : ℚ))
    (hGate : ∀ v, (gateLo v : ℚ) ≤ G.indegree x v ∧ G.indegree x v ≤ (gateHi v : ℚ)) :
    ∃ F : A → ℕ, G.Balanced F ∧
      (∀ a, lo a ≤ F a ∧ F a ≤ hi a) ∧
      (∀ v, gateLo v ≤ G.indegree F v ∧ G.indegree F v ≤ gateHi v) ∧
      multisetCost c F ≤ cost c (fun a => x a) := by
  let X := Sum.elim x (G.indegree x)
  let C := Sum.elim c (fun _ : V => (0 : ℝ))
  let L := Sum.elim lo gateLo
  let U := Sum.elim hi gateHi
  have hbalX : G.gated.Balanced X := (G.gated_balanced X).2 fun v => ⟨rfl, hbal v⟩
  have hbounds (a : A ⊕ V) : (L a : ℚ) ≤ X a ∧ X a ≤ (U a : ℚ) :=
    Sum.casesOn a hArc hGate
  obtain ⟨Y, hY, hYbounds, hYcost⟩ := rounding G.gated C L U X hbalX hbounds
  let F := Y ∘ Sum.inl
  have hf v := (G.gated_balanced Y).mp hY v
  refine ⟨F, fun v => (hf v).1.trans (hf v).2, fun a => hYbounds (.inl a),
    fun v => (hf v).1.symm ▸ hYbounds (.inr v), ?_⟩
  unfold multisetCost cost at *
  simp only [Fintype.sum_sum_type, C, X, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero] at hYcost
  exact hYcost

end Network
end ATSP
