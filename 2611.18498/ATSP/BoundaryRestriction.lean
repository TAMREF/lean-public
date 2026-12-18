import ATSP.Augmentation

open scoped BigOperators

namespace ATSP.Network

variable {V A : Type*} (G : Network V A)

noncomputable section
open Classical

/-- Retain precisely the arc copies with both endpoints in the region. -/
def restrictArcs (W : Set V) (F : A → ℕ) : A → ℕ :=
  fun a => if G.tail a ∈ W ∧ G.head a ∈ W then F a else 0

theorem restrictArcs_le (W : Set V) (F : A → ℕ) (a : A) :
    G.restrictArcs W F a ≤ F a := by
  unfold restrictArcs
  split <;> omega

theorem inside_restrictArcs (W : Set V) (F : A → ℕ) :
    G.inside (G.restrictArcs W F) W := by
  intro a ha
  by_contra hn
  simp [restrictArcs, hn] at ha

section FiniteArcs

variable [Fintype A]

/-- Removing arcs outside a region cannot disconnect its vertices from a connected
backbone when the added multiset has no arc crossing the region's boundary.
A backbone edge reconnects its endpoint directly to the root; every other edge
of a path ending in the region is retained. -/
theorem weakReach_restrictArcs (B : G.Backbone) {W : Set V} {F : A → ℕ}
    (hcross : ∀ a, 0 < F a → (G.tail a ∈ W ↔ G.head a ∈ W))
    {v : V} (hv : v ∈ W) (h : G.weakReach (B.arcs + F) B.root v) :
    G.weakReach (B.arcs + G.restrictArcs W F) B.root v := by
  revert hv
  induction h with
  | refl => exact fun _ => .refl
  | @tail u v hp he ih =>
    intro hv
    obtain ⟨a, ha, he⟩ := he
    by_cases hb : 0 < B.arcs a
    · apply G.weakReach_mono (fun a => Nat.le_add_right (B.arcs a) _)
      exact B.connected v ⟨a, hb, he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
    · have hf : 0 < F a := by
        change 0 < B.arcs a + F a at ha
        omega
      have hends : G.tail a ∈ W ∧ G.head a ∈ W := by
        rcases he with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · have hhW : G.head a ∈ W := hh ▸ hv
          exact ⟨(hcross a hf).mpr hhW, hhW⟩
        · have htW : G.tail a ∈ W := ht ▸ hv
          exact ⟨htW, (hcross a hf).mp htW⟩
      have hu : u ∈ W := he.elim (fun h => h.1 ▸ hends.1) (fun h => h.1 ▸ hends.2)
      apply Relation.ReflTransGen.tail (ih hu)
      refine ⟨a, ?_, he⟩
      have hr : 0 < G.restrictArcs W F a := by simp [restrictArcs, hends, hf]
      exact hr.trans_le (Nat.le_add_left _ _)

/-- A union of whole weak components of a balanced multiset remains balanced. -/
theorem balanced_restrictArcs {W : Set V} {F : A → ℕ} (hF : G.Balanced F)
    (hcross : ∀ a, 0 < F a → (G.tail a ∈ W ↔ G.head a ∈ W)) :
    G.Balanced (G.restrictArcs W F) := by
  intro v
  have hI (a : A) (ha : G.head a = v) :
      G.restrictArcs W F a = if v ∈ W then F a else 0 := by
    by_cases hp : 0 < F a
    · have hiff := hcross a hp
      simp only [restrictArcs, hiff, and_self, ha]
    · simp [restrictArcs, Nat.eq_zero_of_not_pos hp]
  have hO (a : A) (ha : G.tail a = v) :
      G.restrictArcs W F a = if v ∈ W then F a else 0 := by
    by_cases hp : 0 < F a
    · have hiff := hcross a hp
      simp only [restrictArcs, ← hiff, and_self, ha]
    · simp [restrictArcs, Nat.eq_zero_of_not_pos hp]
  by_cases hv : v ∈ W
  · calc
      G.indegree (G.restrictArcs W F) v = G.indegree F v := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : G.head a = v <;> simp [ha, hI, hv]
      _ = G.outdegree F v := hF v
      _ = G.outdegree (G.restrictArcs W F) v := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : G.tail a = v <;> simp [ha, hO, hv]
  · have hz : G.indegree (G.restrictArcs W F) v = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : G.head a = v <;> simp [ha, hI, hv]
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : G.tail a = v <;> simp [ha, hO, hv]

/-- A balanced multiset with no boundary crossings can be restricted to a region
while preserving every attachment to the inherited backbone. -/
theorem augments_restrictArcs (B : G.Backbone) {W : Set V} {F : A → ℕ}
    (hF : G.Balanced F)
    (hcross : ∀ a, 0 < F a → (G.tail a ∈ W ↔ G.head a ∈ W))
    (hspan : ∀ v ∈ W, G.weakReach (B.arcs + F) B.root v) :
    G.Augments W B (G.restrictArcs W F) :=
  ⟨G.balanced_restrictArcs hF hcross, G.inside_restrictArcs W F,
    fun v hv => G.weakReach_restrictArcs B hcross hv (hspan v hv)⟩

theorem multisetCost_restrictArcs_le (W : Set V) (F : A → ℕ) {c : A → ℝ}
    (hc : ∀ a, 0 ≤ c a) :
    multisetCost c (G.restrictArcs W F) ≤ multisetCost c F := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.restrictArcs_le W F a)) (hc a)

end FiniteArcs
end
end ATSP.Network
