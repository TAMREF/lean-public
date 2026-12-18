import ATSP.Walk

open scoped BigOperators

namespace ATSP.Network

variable {V A : Type*} (G : Network V A)

theorem weakReach_symm {F : A → ℕ} {u v : V} (h : G.weakReach F u v) :
    G.weakReach F v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e, he, huv⟩ := hstep
    have hback := Relation.ReflTransGen.single
      (r := fun u v => ∃ e, 0 < F e ∧
        (G.tail e = u ∧ G.head e = v ∨ G.head e = u ∧ G.tail e = v))
      ⟨e, he, huv.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
    exact hback.trans ih

theorem weakReach_arc {F : A → ℕ} {a : A} (h : 0 < F a) :
    G.weakReach F (G.tail a) (G.head a) :=
  Relation.ReflTransGen.single ⟨a, h, Or.inl ⟨rfl, rfl⟩⟩

noncomputable section
open Classical

/-- Restrict a multiset to the component containing the marked vertex. -/
def componentArcs (F : A → ℕ) (root : V) : A → ℕ :=
  fun a => if G.weakReach F root (G.tail a) then F a else 0

theorem componentArcs_le (F : A → ℕ) (root : V) (a : A) :
    G.componentArcs F root a ≤ F a := by
  unfold componentArcs
  split <;> omega

theorem weakReach_component {F : A → ℕ} {root v : V} (h : G.weakReach F root v) :
    G.weakReach (G.componentArcs F root) root v := by
  induction h with
  | refl => exact .refl
  | tail hp he ih =>
    obtain ⟨a, ha, hends⟩ := he
    have ht : G.weakReach F root (G.tail a) := hends.elim (fun h => h.1 ▸ hp)
      (fun h => h.2 ▸ (Relation.ReflTransGen.tail hp ⟨a, ha, hends⟩))
    exact .tail ih ⟨a, by simpa [componentArcs, ht] using ha, hends⟩

section Balanced

variable [Fintype A]

/-- Restricting to a whole weak component preserves balance. -/
theorem balanced_component {F : A → ℕ} (hF : G.Balanced F) (root : V) :
    G.Balanced (G.componentArcs F root) := by
  intro v
  have hI (a : A) (ha : G.head a = v) :
      G.componentArcs F root a = if G.weakReach F root v then F a else 0 := by
    by_cases hp : 0 < F a
    · have hr := ha ▸ G.weakReach_arc hp
      have ht : G.weakReach F root (G.tail a) ↔ G.weakReach F root v :=
        ⟨fun h => h.trans hr, fun h => h.trans (G.weakReach_symm hr)⟩
      simp [componentArcs, ht]
    · simp [componentArcs, Nat.eq_zero_of_not_pos hp]
  have hO (a : A) (ha : G.tail a = v) :
      G.componentArcs F root a = if G.weakReach F root v then F a else 0 := by
    simp [componentArcs, ha]
  by_cases hv : G.weakReach F root v
  · calc
      G.indegree (G.componentArcs F root) v = G.indegree F v := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : G.head a = v <;> simp [ha, hI, hv]
      _ = G.outdegree F v := hF v
      _ = G.outdegree (G.componentArcs F root) v := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : G.tail a = v <;> simp [ha, hO, hv]
  · have hz : G.indegree (G.componentArcs F root) v = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : G.head a = v <;> simp [ha, hI, hv]
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : G.tail a = v <;> simp [ha, hO, hv]

/-- A maximal actual component can be reused as the child's seed. -/
def componentBackbone {F : A → ℕ} (hF : G.Balanced F) (root : V) : G.Backbone where
  arcs := G.componentArcs F root
  root := root
  balanced := G.balanced_component hF root
  connected := by
    rintro v ⟨a, ha, hv⟩
    have hr : G.weakReach F root (G.tail a) := by
      by_contra hn
      simp [componentArcs, hn] at ha
    apply G.weakReach_component
    rcases hv with rfl | hv
    · exact hr
    · exact hr.trans (hv ▸ G.weakReach_arc (ha.trans_le (G.componentArcs_le F root a)))

/-- A retained path lies in the actual component of its entry port, so
its whole vertex set is available when measuring that component's coverage. -/
theorem Walk.subset_component {G : Network V A} {F : A → ℕ} (hF : G.Balanced F)
    {u v : V} (P : G.Walk u v) (h : ∀ a, P.counts a ≤ F a) :
    P.vertices ⊆ (G.componentBackbone hF u).vertices := by
  intro z hz
  have hr := G.weakReach_component (P.weakReach_of_counts_le h hz)
  cases hr with
  | refl => exact Or.inl rfl
  | tail _ he =>
    obtain ⟨a, ha, hends⟩ := he
    exact Or.inr ⟨a, ha, hends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩

end Balanced
end
end ATSP.Network
