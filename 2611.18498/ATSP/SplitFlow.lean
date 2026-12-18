import ATSP.Network
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace ATSP.Network

variable {V A : Type*}

noncomputable section

def divergence [Fintype A] (G : Network V A) (f : A → ℝ) (v : V) : ℝ :=
  G.outdegree f v - G.indegree f v

/-- The lower-layer flow saturates forward arcs and omits backward arcs. -/
structure Witness [Fintype A] (G : Network V A) (rank : V → ℕ) (B : Set V)
    (x f : A → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ f e
  le_flow : ∀ e, f e ≤ x e
  forward : ∀ e, rank (G.tail e) < rank (G.head e) → f e = x e
  backward : ∀ e, rank (G.head e) < rank (G.tail e) → f e = 0
  divergence_nonneg : ∀ v ∉ B, 0 ≤ G.divergence f v

/-- The upper and lower copies balance with the positive and negative parts
of the lower divergence as their switch flows. -/
theorem split_balance [Fintype A] (G : Network V A) {x f : A → ℝ}
    (hx : G.Balanced x) (v : V) :
    let down := max (G.divergence f v) 0
    let up := max (-G.divergence f v) 0
    G.indegree f v + down = G.outdegree f v + up ∧
      G.indegree (x - f) v + up = G.outdegree (x - f) v + down := by
  classical
  have split (endpoint : A → V) :
      (∑ a, if endpoint a = v then (x - f) a else 0) =
        (∑ a, if endpoint a = v then x a else 0) -
        (∑ a, if endpoint a = v then f a else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : endpoint a = v <;> simp [h]
  have hin : G.indegree (x - f) v = G.indegree x v - G.indegree f v := split G.head
  have hout : G.outdegree (x - f) v = G.outdegree x v - G.outdegree f v := split G.tail
  simp only [hin, hout, divergence]
  have hbal := hx v
  rcases le_total (G.outdegree f v - G.indegree f v) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    constructor <;> linarith
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    constructor <;> linarith

theorem Witness.no_upward_switch [Fintype A] {G : Network V A} {rank : V → ℕ}
    {B : Set V} {x f : A → ℝ} (h : G.Witness rank B x f) {v : V} (hv : v ∉ B) :
    max (-G.divergence f v) 0 = 0 :=
  max_eq_right (neg_nonpos.mpr (h.divergence_nonneg v hv))

/-- A split arc either stays in a layer or is a switch at a single vertex.
The Boolean coordinate is true in the upper layer. -/
inductive SplitStep (G : Network V A) (B : Set V) (lower upper : A → Prop) :
    V × Bool → V × Bool → Prop
  | lowerArc (a : A) : lower a → SplitStep G B lower upper (G.tail a, false) (G.head a, false)
  | upperArc (a : A) : upper a → SplitStep G B lower upper (G.tail a, true) (G.head a, true)
  | down (v : V) : SplitStep G B lower upper (v, true) (v, false)
  | up (v : V) : v ∈ B → SplitStep G B lower upper (v, false) (v, true)

private theorem lower_stays_lower {G : Network V A} {B : Set V} {lower upper : A → Prop}
    {u v : V × Bool} (h : G.SplitStep B lower upper u v) (hu : u.1 ∉ B)
    (hlo : u.2 = false) : v.2 = false := by
  cases h with
  | lowerArc => rfl
  | upperArc => simp at hlo
  | down => simp at hlo
  | up _ hB => exact False.elim (hu hB)

/-- A private-to-private segment starts low and ends high. If its vertices
avoid real backbone vertices, it cannot contain the required upward switch.
This formulation allows private endpoints while excluding private switches. -/
theorem private_segment_attachment {G : Network V A} {B : Set V} {lower upper : A → Prop}
    {u v : V}
    (walk : Relation.ReflTransGen
      (fun a b => G.SplitStep B lower upper a b ∧ a.1 ∉ B) (u, false) (v, true)) :
    False := by
  have hl {p : V × Bool} (h : Relation.ReflTransGen
      (fun a b => G.SplitStep B lower upper a b ∧ a.1 ∉ B) (u, false) p) :
      p.2 = false := by
    induction h with
    | refl => rfl
    | tail _ hab ih => exact lower_stays_lower hab.1 hab.2 ih
  cases hl walk

/-- A lower arc on a split circuit disjoint from the backbone would
have a lower-only return path. This is impossible when the lower
support is acyclic. The supplied return segment may be empty for a loop. -/
theorem lower_circuit_hits_backbone {G : Network V A} {B : Set V} {lower upper : A → Prop}
    (acyclic : ∀ a, lower a → ¬ Relation.ReflTransGen
      (fun u v => ∃ b, lower b ∧ G.tail b = u ∧ G.head b = v) (G.head a) (G.tail a))
    {a : A} (ha : lower a)
    (walk : Relation.ReflTransGen
      (fun u v => G.SplitStep B lower upper u v ∧ u.1 ∉ B)
      (G.head a, false) (G.tail a, false)) : False := by
  have lowerPath {v : V × Bool}
      (h : Relation.ReflTransGen
        (fun u v => G.SplitStep B lower upper u v ∧ u.1 ∉ B) (G.head a, false) v) :
      v.2 = false ∧ Relation.ReflTransGen
        (fun u v => ∃ b, lower b ∧ G.tail b = u ∧ G.head b = v) (G.head a) v.1 := by
    induction h with
    | refl => exact ⟨rfl, .refl⟩
    | tail _ hs ih =>
      obtain ⟨he, hno⟩ := hs
      cases he with
      | lowerArc b hb => exact ⟨rfl, .tail ih.2 ⟨b, hb, rfl, rfl⟩⟩
      | upperArc => simp at ih
      | down => simp at ih
      | up _ hb => exact (hno hb).elim
  exact acyclic a ha (lowerPath walk).2

/-- Ranks cannot change on an upper-only circuit. The two directed
segments specify the rest of the circuit around its marked arc. -/
theorem upper_circuit_arc_local {G : Network V A} {F : A → ℕ} {rank : V → ℕ}
    (horder : ∀ e, 0 < F e → rank (G.head e) ≤ rank (G.tail e))
    {a : A} {v : V} (ha : 0 < F a)
    (before : G.directedReach F v (G.tail a))
    (after : G.directedReach F (G.head a) v) :
    rank (G.head a) = rank (G.tail a) := by
  have monotone {u w : V} (h : G.directedReach F u w) : rank w ≤ rank u := by
    induction h with
    | refl => exact le_rfl
    | tail _ he ih =>
      obtain ⟨e, hpos, htail, hhead⟩ := he
      exact (hhead ▸ htail ▸ horder e hpos).trans ih
  exact le_antisymm (horder a ha) ((monotone before).trans (monotone after))

end
end ATSP.Network
