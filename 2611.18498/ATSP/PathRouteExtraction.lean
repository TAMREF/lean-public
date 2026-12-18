import ATSP.PathComponentRoutes
import ATSP.LaminarRegions

/-! Extract the original component routes from one fixed canonical-path
family on the fresh-vertex invocation instance. The diameter witnesses are
maxima of that same family, so augmentation and both initial walks use
identical component parameters. -/

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] {G : Network V A}
variable {c : A → ℝ} {s t : V} (N : G.PathNormalizedData c s t)

namespace PathNormalizedData

/-- Every original support component is an actual proper region of the
fresh-vertex strongly laminar instance. -/
def componentRegion (i : Fin N.components.count) :
    (G.pathExtension s t).LaminarRegion (N.extension N.positive_cut_contained) :=
  ⟨pathLift (N.components.part i), Or.inl (Finset.mem_image.mpr
    ⟨N.components.part i, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), rfl⟩)⟩

def componentPort (i : Fin N.components.count) (u : {v // v ∈ N.components.part i}) :
    ↥((N.componentRegion i).1 : Set (Option V)) :=
  ⟨some u.1, (mem_pathLift _ _).mpr u.2⟩

private def originalPort (i : Fin N.components.count)
    (u : ↥((N.componentRegion i).1 : Set (Option V))) : {v // v ∈ N.components.part i} :=
  ⟨(Finset.mem_image.mp u.2).choose, (Finset.mem_image.mp u.2).choose_spec.1⟩

private theorem componentPort_originalPort (i : Fin N.components.count)
    (u : ↥((N.componentRegion i).1 : Set (Option V))) :
    N.componentPort i (N.originalPort i u) = u := by
  apply Subtype.ext
  exact (Finset.mem_image.mp u.2).choose_spec.2

private theorem extension_visited_mass (i : Fin N.components.count) (U : Set V) :
    (∑ L ∈ ATSP.descendants N.extensionFamily (pathLift (N.components.part i)),
      if ((↑L : Set (Option V)) ∩ (some '' U)).Nonempty then 2 * N.extensionWeight L else 0) =
      N.componentCoverage i U := by
  classical
  rw [N.extension_descendants, Finset.sum_image (fun _ _ _ _ h => pathLift_inj.mp h)]
  apply Finset.sum_congr rfl
  intro L hL
  rw [N.extensionWeight_original (Finset.mem_filter.mp hL).1]
  have hhit : ((↑(pathLift L) : Set (Option V)) ∩ (some '' U)).Nonempty ↔
      ((↑L : Set V) ∩ U).Nonempty := by
    rw [coe_pathLift]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, ⟨z, hz, he⟩⟩
      cases Option.some.inj he
      exact ⟨v, hv, hz⟩
    · rintro ⟨v, hv, hu⟩
      exact ⟨some v, ⟨v, hv, rfl⟩, ⟨v, hu, rfl⟩⟩
  rw [hhit]

/-- Project a particular fixed canonical path. Its augmented price and
coverage are exactly the original component quantities. -/
theorem project_component_path
    (P : (G.pathExtension s t).LaminarPaths (N.extension N.positive_cut_contained).family)
    (i : Fin N.components.count) (u v : {v // v ∈ N.components.part i}) :
    ∃ Q : G.Walk u.1 v.1, Q.vertices ⊆ (↑(N.components.part i) : Set V) ∧
      (N.componentEndpointWeight i u.1 + multisetCost N.arcCost Q.counts +
        N.componentEndpointWeight i v.1 =
          P.augmentedCost (G.pathExtension s t) (N.extension N.positive_cut_contained)
            (N.componentRegion i) (N.componentPort i u) (N.componentPort i v)) ∧
      (N.componentEndpointWeight i u.1 + multisetCost N.arcCost Q.counts +
        N.componentEndpointWeight i v.1 = N.componentCoverage i Q.vertices) := by
  let R := P.path (N.componentRegion i) (N.componentPort i u) (N.componentPort i v)
  have hR : R.vertices ⊆ some '' (↑(N.components.part i) : Set V) := by
    simpa only [componentRegion, R, coe_pathLift] using
      P.inside (N.componentRegion i) (N.componentPort i u) (N.componentPort i v)
  obtain ⟨Q, hQ, hV, hA, hcost⟩ := R.project_internal_pathExtension
    (↑(N.components.part i) : Set V) hR (Sum.elim N.arcCost (fun _ => 0))
  dsimp only [componentPort] at R hR hV hA hcost
  have hprice : multisetCost N.arcCost Q.counts =
      multisetCost ((N.extension N.positive_cut_contained).arcCost (G.pathExtension s t)) R.counts := by
    exact hcost.trans (N.extension_internal_multisetCost N.positive_cut_contained i R.counts
      (R.inside hR)).symm
  have haug : N.componentEndpointWeight i u.1 + multisetCost N.arcCost Q.counts +
      N.componentEndpointWeight i v.1 =
      P.augmentedCost (G.pathExtension s t) (N.extension N.positive_cut_contained)
        (N.componentRegion i) (N.componentPort i u) (N.componentPort i v) := by
    unfold LaminarPaths.augmentedCost
    change _ = (N.extension N.positive_cut_contained).endpointWeight (G.pathExtension s t)
      (pathLift (N.components.part i)) (some u.1) +
      multisetCost ((N.extension N.positive_cut_contained).arcCost (G.pathExtension s t)) R.counts +
      (N.extension N.positive_cut_contained).endpointWeight (G.pathExtension s t)
        (pathLift (N.components.part i)) (some v.1)
    rw [N.extension_endpointWeight, N.extension_endpointWeight, ← hprice]
    rfl
  refine ⟨Q, hQ, haug, ?_⟩
  rw [haug]
  unfold LaminarPaths.augmentedCost
  rw [P.coverage_identity]
  change (∑ L ∈ ATSP.descendants N.extensionFamily (pathLift (N.components.part i)),
    if ((↑L : Set (Option V)) ∩ R.vertices).Nonempty then 2 * N.extensionWeight L else 0) = _
  rw [← hV]
  exact N.extension_visited_mass i Q.vertices

/-- The actual route bundle and every augmentation bound share the same
fixed canonical family and the same attained component diameters. -/
theorem component_routes_from_fixed_paths
    (P : (G.pathExtension s t).LaminarPaths (N.extension N.positive_cut_contained).family) :
    ∃ R : N.ComponentRoutes, ∀ i u v,
      P.augmentedCost (G.pathExtension s t) (N.extension N.positive_cut_contained)
        (N.componentRegion i) u v ≤ R.diameter i := by
  choose route hinside hprice hcoverage using N.project_component_path P
  have hdiam (i : Fin N.components.count) : ∃ d : ℝ,
      (∃ u v, P.augmentedCost (G.pathExtension s t) (N.extension N.positive_cut_contained)
        (N.componentRegion i) u v = d) ∧
      (∀ u v, P.augmentedCost (G.pathExtension s t) (N.extension N.positive_cut_contained)
        (N.componentRegion i) u v ≤ d) := by
    have hi : (N.componentRegion i).1.Nonempty := by
      obtain ⟨v, hv⟩ := N.components.part_nonempty i
      exact ⟨some v, (mem_pathLift _ _).mpr hv⟩
    obtain ⟨d, B, hattained, hupper, _⟩ := P.diameter_seed (G.pathExtension s t)
      (N.extension N.positive_cut_contained) (N.componentRegion i) hi
    exact ⟨d, hattained, hupper⟩
  choose d hattained hupper using hdiam
  refine ⟨{
    path := route
    inside := hinside
    coverage := hcoverage
    diameter := d
    upper := ?_
    attained := ?_
  }, hupper⟩
  · intro i u v
    exact (hprice i u v).trans_le (hupper i (N.componentPort i u) (N.componentPort i v))
  · intro i
    obtain ⟨u, v, huv⟩ := hattained i
    refine ⟨N.originalPort i u, N.originalPort i v, ?_⟩
    rw [hprice, N.componentPort_originalPort, N.componentPort_originalPort]
    exact huv

end PathNormalizedData
end
end ATSP.Network
