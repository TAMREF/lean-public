import ATSP.CoverAssemble
import ATSP.MergeHistory

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- The parts of a merge cover are the components of the permanent
multiset outside the connected backbone, including empty singletons. -/
def mergeShore (B : G.Backbone) (H : A → ℕ) (W : Set V) : Prop :=
  ∃ v, ¬ G.weakReach (B.arcs + H) B.root v ∧ W = {u | G.weakReach (B.arcs + H) v u}

omit [Fintype V] in
theorem Backbone.reaches_vertex {G : Network V A}
    (B : G.Backbone) {v : V} (hv : v ∈ B.vertices) : G.weakReach B.arcs B.root v := by
  rcases hv with rfl | hv
  · exact .refl
  · exact B.connected v hv

omit [Fintype V] in
theorem mergeShore_away (B : G.Backbone) (H : A → ℕ) {W : Set V} (hW : G.mergeShore B H W)
    {v : V} (hv : v ∈ W) : ¬ G.weakReach (B.arcs + H) B.root v := by
  obtain ⟨u, hu, rfl⟩ := hW
  exact fun h => hu (h.trans (G.weakReach_symm hv))

omit [Fintype V] in
theorem mergeShore_disjoint (B : G.Backbone) (H : A → ℕ) {W S : Set V}
    (hW : G.mergeShore B H W) (hS : G.mergeShore B H S) (hne : W ≠ S) :
    Disjoint W S := by
  obtain ⟨w, -, rfl⟩ := hW
  obtain ⟨s, -, rfl⟩ := hS
  refine Set.disjoint_left.mpr fun v hw hs => hne ?_
  have hws := hw.trans (G.weakReach_symm hs)
  ext u
  exact ⟨fun h => (G.weakReach_symm hws).trans h, fun h => hws.trans h⟩

omit [Fintype V] in
theorem mergeShore_rank (B : G.Backbone) (H : A → ℕ) (rank : V → ℕ)
    (hlocal : ∀ a, 0 < H a → rank (G.tail a) = rank (G.head a))
    {W : Set V} (hW : G.mergeShore B H W) :
    ∀ u v, u ∈ W → v ∈ W → rank u = rank v := by
  intro u v hu hv
  obtain ⟨w, hw, rfl⟩ := hW
  have eqRank {s : V} (h : G.weakReach (B.arcs + H) w s) : rank w = rank s := by
    induction h with
    | refl => rfl
    | tail hr he ih =>
      obtain ⟨a, ha, he⟩ := he
      have hp : 0 < H a := by
        by_contra! hn
        have hb : 0 < B.arcs a := by
          change 0 < B.arcs a + H a at ha
          omega
        have hAt : _ ∈ B.vertices :=
          Or.inr ⟨a, hb, he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
        exact hw ((G.weakReach_add_left (B.reaches_vertex hAt)).trans (G.weakReach_symm hr))
      exact ih.trans (he.elim (fun h => h.1 ▸ h.2 ▸ hlocal a hp)
        (fun h => h.1 ▸ h.2 ▸ (hlocal a hp).symm))
  exact (eqRank hu).symm.trans (eqRank hv)

/-- The fixed quotient data used for all calls in a merge. Only cuts
of the real vertices are required, so private vertices may have
fractional indegree less than one. -/
structure MergeCoverInput (B : G.Backbone) where
  x : A → ℚ
  witness : A → ℚ
  objective : A → ℝ
  rank : V → ℕ
  designated : Set V
  balanced : G.Balanced x
  feasible : G.Witness rank B.vertices (fun a => (x a : ℝ)) (fun a => (witness a : ℝ))
  cuts : ∀ S : Set V, S.Nonempty → S ⊆ B.verticesᶜ →
    1 ≤ G.incoming (fun a => (x a : ℝ)) S
  designatedOutside : designated ⊆ B.verticesᶜ
  unit : ∀ v ∈ designated, G.indegree x v = 1 ∧ G.outdegree x v = 1
  nonnegative : ∀ a, G.tail a ∉ B.vertices → G.head a ∉ B.vertices → 0 ≤ objective a

/-- Invoke the proved cover theorem on the actual current components. The
split circuit list records the port pairings for later restoration. -/
theorem merge_cover_call (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (rounding : BoundedCirculationRounding)
    (B : G.Backbone) (D : G.MergeCoverInput B) (H : A → ℕ)
    (hlocal : ∀ a, 0 < H a → D.rank (G.tail a) = D.rank (G.head a)) :
    ∃ (F : A → ℕ) (C : List G.coverSplit.Circuit),
      G.Balanced F ∧ F = coverProjection (C.map Circuit.counts).sum ∧
      (∀ W, G.mergeShore B H W → 0 < G.incoming F W) ∧
      (∀ a, 0 < F a → (∀ w ∈ B.vertices, ¬ G.weakReach F (G.tail a) w) →
        D.rank (G.tail a) = D.rank (G.head a)) ∧
      (∀ v ∈ D.designated, G.indegree F v ≤ 4 ∧
        ((∀ w ∈ B.vertices, ¬ G.weakReach F v w) → G.indegree F v ≤ 2)) ∧
      multisetCost D.objective F ≤ 2 * cost D.objective (fun a => (D.x a : ℝ)) ∧
      ∀ e, 0 < (C.map Circuit.counts).sum e → G.CoverSplitAllowed D.x D.rank B.vertices e := by
  let I := {W : Set V // G.mergeShore B H W}
  letI : Fintype I := Fintype.ofFinite _
  let part (i : I) := i.1
  have hW (i : I) : (part i).Nonempty := by
    obtain ⟨v, -, hv⟩ := i.2
    refine ⟨v, ?_⟩
    change v ∈ i.1
    rw [hv]
    exact .refl
  have hWB (i : I) : part i ⊆ B.verticesᶜ :=
    fun v hv hb => G.mergeShore_away B H i.2 hv (G.weakReach_add_left (B.reaches_vertex hb))
  obtain ⟨F, C, hb, heq, hcross, hneut, hdeg, hcost, -, hallowed⟩ :=
    G.subtour_cover lp maxflow rounding D.x D.witness D.objective D.rank B.vertices D.designated part
      D.balanced D.feasible hW hWB
      (fun i j h => G.mergeShore_disjoint B H i.2 j.2 (fun he => h (Subtype.ext he)))
      (fun i => G.mergeShore_rank B H D.rank hlocal i.2)
      (fun i S hS hsub => D.cuts S hS (hsub.trans (hWB i)))
      D.designatedOutside D.unit D.nonnegative
  exact ⟨F, C, hb, heq, fun W hw => hcross ⟨W, hw⟩, fun a ha h => (hneut a ha h).symm, hdeg, hcost, hallowed⟩

end ATSP.Network
