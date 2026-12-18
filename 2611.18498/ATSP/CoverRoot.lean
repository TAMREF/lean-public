import ATSP.CoverPacking
import ATSP.CoverSplit

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A U : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- Contract vertices while keeping all arc labels, including both
ports of every boundary arc. -/
def mapCoverVertices (p : V → U) : Network U A where
  tail := p ∘ G.tail
  head := p ∘ G.head

theorem mapCoverVertices_balanced {R : Type*} [AddCommMonoid R]
    {x : A → R} (hx : G.Balanced x) (p : V → U) :
    (G.mapCoverVertices p).Balanced x := by
  intro u
  have sum_preimage (e : A → V) :
      (∑ a, if p (e a) = u then x a else 0) =
        ∑ v, if p v = u then (∑ a, if e a = v then x a else 0) else 0 := by
    have h (v : V) :
        (if p v = u then (∑ a, if e a = v then x a else 0) else 0) =
          ∑ a, if e a = v then (if p v = u then x a else 0) else 0 := by
      by_cases hv : p v = u <;> simp [hv]
    simp_rw [h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by simp
  change (∑ a, if p (G.head a) = u then x a else 0) =
    ∑ a, if p (G.tail a) = u then x a else 0
  rw [sum_preimage, sum_preimage]
  exact Finset.sum_congr rfl fun v _ => by
    change (if p v = u then G.indegree x v else 0) =
      if p v = u then G.outdegree x v else 0
    rw [hx v]

omit [Fintype V] in
theorem mapCoverVertices_incoming {R : Type*} [AddCommMonoid R]
    (x : A → R) (p : V → U) (S : Set U) :
    (G.mapCoverVertices p).incoming x S = G.incoming x (p ⁻¹' S) := rfl

noncomputable def regionRoot (W : Set V) (v : V) : Option V :=
  if v ∈ W then some v else none

noncomputable def rootedRegion (W : Set V) : Network (Option V) A :=
  G.mapCoverVertices (regionRoot W)

theorem rootedRegion_balanced {R : Type*} [AddCommMonoid R]
    {x : A → R} (hx : G.Balanced x) (W : Set V) :
    (G.rootedRegion W).Balanced x := G.mapCoverVertices_balanced hx _

/-- In the small-cut branch, every root-to-lower-hub cut contains the
incoming lower arcs of its lower shore. Therefore the lower cut bound
is enough for packing in the actual split graph rooted outside the
atom. The paths in the return list stay lower until they exit. -/
theorem small_upper_half_paths (maxflow : CoverMaxFlow)
    (z : (A × Bool) ⊕ (V × Bool) → ℚ) (hbal : G.coverSplit.Balanced z)
    (hpos : ∀ e, 0 ≤ z e)
    (W : Set V) (w : V) (hw : w ∈ W)
    (hcut : ∀ S : Set V, S.Nonempty → S ⊆ W →
      1 / 2 ≤ G.incoming (fun a => z (.inl (a, false))) S) :
    let K := G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)
    ∃ (scale : ℕ) (forward : List (K.Walk none (some (w, false))))
      (backward : List (K.Walk (some (w, false)) none)),
      0 < scale ∧ forward.length = scale ∧ backward.length = scale ∧
      (∀ P ∈ forward, P.vertexList.Nodup) ∧ (∀ Q ∈ backward, Q.vertexList.Nodup) ∧
      ∀ a, (K.pathUsage forward a : ℚ) + (K.pathUsage backward a : ℚ) ≤
        (2 * (scale : ℚ)) * z a := by
  let K := G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)
  apply K.half_hub_paths maxflow z (G.coverSplit.rootedRegion_balanced hbal _) hpos
    none (some (w, false)) (by simp)
  intro S hs ht
  let R := {v ∈ W | some (v, false) ∈ S}
  have hR : R.Nonempty := ⟨w, hw, ht⟩
  have hle := hcut R hR (fun _ h => h.1)
  apply hle.trans
  have henter (a : A) (ha : G.enters R a) : K.enters S (.inl (a, false)) := by
    constructor
    · change regionRoot (Prod.fst ⁻¹' W) (G.tail a, false) ∉ S
      by_cases h : G.tail a ∈ W
      · simp only [regionRoot, Set.mem_preimage, h, if_true]
        exact fun ht => ha.1 ⟨h, ht⟩
      · simpa [regionRoot, h] using hs
    · change regionRoot (Prod.fst ⁻¹' W) (G.head a, false) ∈ S
      simp only [regionRoot, Set.mem_preimage, ha.2.1, if_true]
      exact ha.2.2
  unfold incoming
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hUpper : 0 ≤ ∑ a, if K.enters S (.inl (a, true)) then z (.inl (a, true)) else 0 := by
    refine Finset.sum_nonneg fun a _ => ?_
    split <;> first | exact hpos _ | exact le_rfl
  have hSwitch : 0 ≤ ∑ a : V × Bool, if K.enters S (.inr a) then z (.inr a) else 0 := by
    refine Finset.sum_nonneg fun a _ => ?_
    split <;> first | exact hpos _ | exact le_rfl
  have hLower :
      (∑ a, if G.enters R a then z (.inl (a, false)) else 0) ≤
        ∑ a, if K.enters S (.inl (a, false)) then z (.inl (a, false)) else 0 := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : G.enters R a
    · simp [ha, henter a ha]
    · simp only [if_neg ha]
      split <;> first | exact hpos _ | exact le_rfl
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  linarith

end ATSP.Network
