import ATSP.SplitFlow
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace ATSP.Network

variable {V A : Type*} [Fintype A] (G : Network V A)

theorem incoming_mono {x y : A → ℝ} {S : Set V} (h : ∀ a, G.enters S a → x a ≤ y a) :
    G.incoming x S ≤ G.incoming y S := by
  classical
  exact Finset.sum_le_sum fun a _ => by
    by_cases ha : G.enters S a
    · simpa [ha] using h a ha
    · simp [ha]

/-- Incoming capacity is submodular even with parallel arcs. -/
theorem incoming_submodular {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) (S T : Set V) :
    G.incoming x (S ∩ T) + G.incoming x (S ∪ T) ≤ G.incoming x S + G.incoming x T := by
  classical
  unfold incoming
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hs : G.tail a ∈ S <;> by_cases ht : G.tail a ∈ T <;>
    by_cases hS : G.head a ∈ S <;> by_cases hT : G.head a ∈ T <;>
    simp [enters, hs, ht, hS, hT, hx a]

/-- Intersecting minimum shores inside a part have a minimum intersection.
An inclusion-minimal minimum shore is therefore contained in any minimum
shore that meets it. -/
theorem minimum_shore_nested {x : A → ℝ} (hx : ∀ a, 0 ≤ x a)
    {W S T : Set V} {value : ℝ}
    (hmin : ∀ R : Set V, R.Nonempty → R ⊆ W → value ≤ G.incoming x R)
    (hS : S ⊆ W) (hT : T ⊆ W) (hs : G.incoming x S = value) (ht : G.incoming x T = value)
    (hminimal : ∀ R : Set V, R.Nonempty → R ⊆ S → G.incoming x R = value → R = S)
    (hmeet : (S ∩ T).Nonempty) :
    S ⊆ T := by
  have hu := hmin (S ∪ T) (hmeet.mono Set.inter_subset_left |>.mono Set.subset_union_left)
    (Set.union_subset hS hT)
  have hi := hmin (S ∩ T) hmeet (Set.inter_subset_left.trans hS)
  have hsum := G.incoming_submodular hx S T
  rw [hs, ht] at hsum
  have heq : G.incoming x (S ∩ T) = value := by linarith
  exact (hminimal _ hmeet Set.inter_subset_left heq).symm ▸ Set.inter_subset_right

/-- The cut expression in the capped-flow connector. The inner shore is in
the return layer and the outer shore is in the base layer. -/
noncomputable def connectorCut (base detour : A → ℝ) (inner outer : Set V) : ℝ :=
  G.incoming detour inner + G.incoming base outer

theorem connectorCut_submodular {p k : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hk : ∀ a, 0 ≤ k a)
    (S T U W : Set V) :
    G.connectorCut p k (S ∩ U) (T ∩ W) + G.connectorCut p k (S ∪ U) (T ∪ W) ≤
      G.connectorCut p k S T + G.connectorCut p k U W := by
  unfold connectorCut
  linarith [G.incoming_submodular hp T W, G.incoming_submodular hk S U]

/-- In the capped-flow LP a minimal minimum cut pair is contained in every
minimum pair. Both shores of the intersection contain the target, and the
one-way switch condition remains valid under intersection and union. -/
theorem minimum_connector_pair_nested {p k : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hk : ∀ a, 0 ≤ k a)
    {v : V} {part S T U W : Set V} {value : ℝ}
    (hmin : ∀ inner outer : Set V, v ∈ inner → inner ⊆ outer → outer ⊆ part →
      value ≤ G.connectorCut p k inner outer)
    (hS : v ∈ S) (hST : S ⊆ T) (hT : T ⊆ part)
    (hU : v ∈ U) (hUW : U ⊆ W) (hW : W ⊆ part)
    (hs : G.connectorCut p k S T = value) (hu : G.connectorCut p k U W = value)
    (hminimal : ∀ inner outer : Set V, v ∈ inner → inner ⊆ outer →
      inner ⊆ S → outer ⊆ T → G.connectorCut p k inner outer = value → inner = S ∧ outer = T) :
    S ⊆ U ∧ T ⊆ W := by
  have hinter : S ∩ U ⊆ T ∩ W := Set.inter_subset_inter hST hUW
  have hi := hmin (S ∩ U) (T ∩ W) ⟨hS, hU⟩ hinter (Set.inter_subset_left.trans hT)
  have huni := hmin (S ∪ U) (T ∪ W) (Or.inl hS) (Set.union_subset_union hST hUW) (Set.union_subset hT hW)
  have hsum := G.connectorCut_submodular hp hk S T U W
  rw [hs, hu] at hsum
  have heq : G.connectorCut p k (S ∩ U) (T ∩ W) = value := by linarith
  obtain ⟨h₁, h₂⟩ := hminimal (S ∩ U) (T ∩ W) ⟨hS, hU⟩ hinter Set.inter_subset_left Set.inter_subset_left heq
  exact ⟨h₁.symm ▸ Set.inter_subset_right, h₂.symm ▸ Set.inter_subset_right⟩

end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A : Type*} [Fintype A] (G : Network V A)

/-- Net inflow to a finite set is the sum of its vertex imbalances.
Internal arcs contribute zero and boundary arcs contribute with their sign. -/
theorem cut_imbalance [Fintype V] {K : Type*} [AddCommGroup K] (x : A → K) (S : Set V) :
    G.incoming x S - G.incoming x Sᶜ =
      ∑ v : V, if v ∈ S then G.indegree x v - G.outdegree x v else 0 := by
  have h (endpoint : A → V) :
      (∑ v : V, if v ∈ S then (∑ a, if endpoint a = v then x a else 0) else 0) =
        ∑ a, if endpoint a ∈ S then x a else 0 := by
    have hterm (v : V) :
        (if v ∈ S then (∑ a, if endpoint a = v then x a else 0) else 0) =
          ∑ a, if endpoint a = v then (if v ∈ S then x a else 0) else 0 := by
      by_cases hv : v ∈ S <;> simp [hv]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have hsplit (v : V) :
      (if v ∈ S then G.indegree x v - G.outdegree x v else 0) =
        (if v ∈ S then G.indegree x v else 0) -
          (if v ∈ S then G.outdegree x v else 0) := by
    by_cases hv : v ∈ S <;> simp [hv]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  unfold indegree outdegree
  rw [h G.head, h G.tail]
  unfold incoming
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hh : G.head a ∈ S <;> by_cases ht : G.tail a ∈ S <;>
    simp [enters, hh, ht]

theorem cut_balance [Fintype V] {x : A → ℝ} (hx : G.Balanced x) (S : Set V) :
    G.incoming x S = G.incoming x Sᶜ := by
  have h := G.cut_imbalance x S
  have hb (v : V) : G.indegree x v = G.outdegree x v := hx v
  simp_rw [hb, sub_self, ite_self, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp h

theorem outgoing_le_incoming [Fintype V] {x : A → ℝ} (S : Set V)
    (h : ∀ v ∈ S, G.outdegree x v ≤ G.indegree x v) :
    G.incoming x Sᶜ ≤ G.incoming x S := by
  rw [← sub_nonneg, G.cut_imbalance]
  refine Finset.sum_nonneg fun v _ => ?_
  by_cases hv : v ∈ S
  · simp [hv, h v hv]
  · simp [hv]

end ATSP.Network
