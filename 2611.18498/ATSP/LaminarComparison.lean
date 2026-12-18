import ATSP.PrivateMergeInput
import ATSP.LaminarRegions

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

noncomputable section

private theorem weighted_returns {T : Type} [Fintype T]
    (mass : T → T → ℚ) (hn : ∀ v u, 0 ≤ mass v u) (c : T → T → ℝ) :
    (∑ j : ReturnLabel mass, (mass j.1.1 j.1.2 : ℝ) * c j.1.1 j.1.2) =
      transportCost (fun v u => (mass v u : ℝ)) c := by
  let f (p : T × T) := (mass p.1 p.2 : ℝ) * c p.1 p.2
  let s : Finset (T × T) := Finset.univ.filter (fun p => 0 < mass p.1 p.2)
  change (∑ j : ReturnLabel mass, f j.1) = _
  rw [← Finset.sum_subtype s (fun p => by simp [s]) f, Finset.sum_filter]
  unfold transportCost
  change (∑ p : T × T, if 0 < mass p.1 p.2 then f p else 0) = ∑ u, ∑ v, f (u, v)
  rw [← Fintype.sum_prod_type f]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : 0 < mass p.1 p.2
  · exact if_pos hp
  · have hz : mass p.1 p.2 = 0 := le_antisymm (le_of_not_gt hp) (hn p.1 p.2)
    simp [f, hz]

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)

theorem LaminarPaths.reverse_label_cost (W : G.LaminarRegion D) (hW : W.1 ∈ D.family)
    (reverse : Coupling (fun v => (D.exitMass G W.1 v : ℝ)) (fun u => (D.entryMass G W.1 u : ℝ)))
    (mass : ↥(W.1 : Set V) → ↥(W.1 : Set V) → ℚ)
    (hmass : ∀ v u, reverse.mass v u = (mass v u : ℝ))
    (hopt : ∀ Q : Coupling (fun v => (D.exitMass G W.1 v : ℝ)) (fun u => (D.entryMass G W.1 u : ℝ)),
      transportCost reverse.mass (fun v u => multisetCost (D.arcCost G) (P.path W v u).counts) ≤
      transportCost Q.mass (fun v u => multisetCost (D.arcCost G) (P.path W v u).counts)) :
    (∑ j : ReturnLabel mass, (mass j.1.1 j.1.2 : ℝ) *
      (multisetCost (D.arcCost G) (P.path W j.1.1 j.1.2).counts -
        (D.endpointWeight G W.1 j.1.1.1 + D.endpointWeight G W.1 j.1.2.1))) =
      P.regionExterior G D W := by
  let T := ↥(W.1 : Set V)
  let r (v : T) := (D.exitMass G W.1 v : ℝ)
  let p (u : T) := (D.entryMass G W.1 u : ℝ)
  let c (v u : T) := multisetCost (D.arcCost G) (P.path W v u).counts
  let h (v : T) := D.endpointWeight G W.1 v.1
  have hn (v u : T) : 0 ≤ mass v u := Rat.cast_nonneg.mp (hmass v u ▸ reverse.nonneg v u)
  change (∑ j : ReturnLabel mass, (mass j.1.1 j.1.2 : ℝ) * (c j.1.1 j.1.2 - (h j.1.1 + h j.1.2))) =
    P.regionExterior G D W
  rw [weighted_returns mass hn (fun v u => c v u - (h v + h u))]
  simp_rw [← hmass]
  have hs : P.regionExterior G D W = transportCost reverse.mass c - endpointValue r p h h := by
    unfold LaminarPaths.regionExterior
    rw [if_pos hW]
    apply IsLeast.csInf_eq
    exact ⟨⟨reverse, rfl⟩, fun y ⟨Q, he⟩ => he ▸ sub_le_sub_right (hopt Q) _⟩
  rw [hs, ← reverse.endpointValue_eq]
  unfold transportCost
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private theorem surviving_weight_split (W : Finset V) (B : G.Backbone) (w : Finset V → ℝ) :
    (∑ L ∈ survivingDescendants D.family W (B.vertexFinset G), w L) =
      ATSP.coverage D.family w W (B.vertexFinset G) + ∑ L ∈ children D.family W (B.vertexFinset G), w L := by
  let hit := (descendants D.family W).filter (fun L => ¬ Disjoint (B.vertexFinset G) L)
  let child := children D.family W (B.vertexFinset G)
  have hu : survivingDescendants D.family W (B.vertexFinset G) = hit ∪ child := by
    ext L
    change L ∈ (descendants D.family W).filter
        (fun L => ¬ Disjoint (B.vertexFinset G) L ∨ L ∈ child) ↔ L ∈ hit ∪ child
    simp only [Finset.mem_filter, Finset.mem_union, hit]
    constructor
    · rintro ⟨hd, hhit | hc⟩
      · exact Or.inl ⟨hd, hhit⟩
      · exact Or.inr hc
    · rintro (⟨hd, hhit⟩ | hc)
      · exact ⟨hd, Or.inl hhit⟩
      · have h := missed_child_data hc
        exact ⟨Finset.mem_filter.mpr ⟨h.1, h.2.1⟩, Or.inr hc⟩

  have hd : Disjoint hit child := by
    apply Finset.disjoint_left.mpr
    intro L hL hC
    have hnot : ¬ Disjoint (B.vertexFinset G) L := by
      exact ((Finset.mem_filter (p := fun L => ¬ Disjoint (B.vertexFinset G) L)).mp hL).2
    exact hnot (missed_child_data hC).2.2
  rw [hu, Finset.sum_union hd]
  rfl

theorem surviving_sum (W : Finset V) (B : G.Backbone) (w : Finset V → ℝ) :
    (∑ L ∈ descendants D.family W, w L) =
      (∑ L ∈ survivingDescendants D.family W (B.vertexFinset G), w L) +
        ∑ L ∈ children D.family W (B.vertexFinset G), ∑ J ∈ descendants D.family L, w J := by
  have h := laminar_partition D.laminar w W (B.vertexFinset G)
  unfold ATSP.volume at h
  rw [h, surviving_weight_split G D W B w, Finset.sum_add_distrib]
  ring

private theorem surviving_weight (W : Finset V) (B : G.Backbone) :
    (∑ L ∈ survivingDescendants D.family W (B.vertexFinset G), 2 * D.weight L) =
      D.regionCoverage G W B + ∑ L ∈ children D.family W (B.vertexFinset G), 2 * D.weight L := by
  rw [surviving_weight_split G D]
  congr 1
  unfold ATSP.coverage StronglyLaminar.regionCoverage
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro L _
  have he : ¬ Disjoint (B.vertexFinset G) L ↔ ((↑L : Set V) ∩ B.vertices).Nonempty := by
    constructor
    · intro hn
      by_contra h
      exact hn (Finset.disjoint_left.mpr fun v hv hvL => h ⟨v, hvL, (Finset.mem_filter.mp hv).2⟩)
    · rintro ⟨v, hvL, hvB⟩ hd
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩) hvL
  by_cases h : ((↑L : Set V) ∩ B.vertices).Nonempty
  · simp only [if_pos h, if_pos (he.mpr h)]
  · simp only [if_neg h, if_neg (fun hn => h (he.mp hn))]

/-- The manuscript's fractional comparison in a proper region, with a
separate labelled private vertex for each positive reverse pair. -/
theorem LaminarPaths.quotient_comparison {J : Type} [Fintype J]
    (W : G.LaminarRegion D) (B : G.Backbone)
    (entry exit : J → {v // v ∈ W.1}) (mass : J → ℚ) (exterior : J → ℝ)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W.1 ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W.1 ⟨u.1, u.2⟩)
    (hext : (∑ j, (mass j : ℝ) * exterior j) = P.regionExterior G D W)
    (lam : ℝ) (τ d forward : Finset V → ℝ) (a b : Finset V → V → ℝ)
    (hdual : ∀ L ∈ children D.family W.1 (B.vertexFinset G),
      endpointValue (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
        (fun u => a L u.1) (fun v => b L v.1) = forward L) :
    let x (e : G.missedArcs D.family W.1 (B.vertexFinset G) D.laminar ⊕ (J × Bool)) : ℝ :=
      (pairedExteriorFlow (fun a => D.x a.1) mass e : ℚ)
    cost (G.privateAdjustedObjective D W.1 B entry exit lam τ d a b exterior) x =
      P.regionExterior G D W + D.regionCoverage G W.1 B +
        ∑ L ∈ children D.family W.1 (B.vertexFinset G), (2 * D.weight L + τ L * d L - lam * forward L) := by
  change cost (G.privateAdjustedObjective D W.1 B entry exit lam τ d a b exterior)
    (fun e => ((pairedExteriorFlow (fun a => D.x a.1) mass e : ℚ) : ℝ)) = _
  rw [G.private_adjusted_fractional_cost D W.1 B entry exit mass hin hout lam τ d forward a b exterior hdual,
    surviving_weight G D W.1 B, hext]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end
end ATSP.Network
