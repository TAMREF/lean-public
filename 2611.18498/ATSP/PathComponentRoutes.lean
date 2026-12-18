import ATSP.PathNormalizedAccounting
import ATSP.PathInitialWalks

/-! The fixed canonical paths, expressed on the original support after
removing the auxiliary vertex. This is internal data extracted from one
LaminarPaths family, not an additional external theorem assumption. -/

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] {G : Network V A}
variable {c : A → ℝ} {s t : V} (N : G.PathNormalizedData c s t)

namespace PathNormalizedData

def componentMass (i : Fin N.components.count) : ℝ :=
  ATSP.volume N.family (fun L => 2 * N.weight L) (N.components.part i)

def componentCoverage (i : Fin N.components.count) (U : Set V) : ℝ :=
  ∑ L ∈ ATSP.descendants N.family (N.components.part i),
    if ((↑L : Set V) ∩ U).Nonempty then 2 * N.weight L else 0

theorem componentCoverage_bounds (i : Fin N.components.count) (U : Set V) :
    0 ≤ N.componentCoverage i U ∧ N.componentCoverage i U ≤ N.componentMass i := by
  exact visited_mass_bounds _ _
    (fun L hL => (N.positive L (Finset.mem_filter.mp hL).1).le) U

theorem componentCoverage_mono (i : Fin N.components.count) {U U' : Set V} (h : U ⊆ U') :
    N.componentCoverage i U ≤ N.componentCoverage i U' := by
  exact visited_mass_mono _ _ (fun L hL => (N.positive L (Finset.mem_filter.mp hL).1).le) h

/-- The projected fixed paths and their actual maximum augmented costs.
The two new initial-walk guarantees are proved from these fields below. -/
structure ComponentRoutes where
  path : ∀ i : Fin N.components.count,
    ∀ u v : {v // v ∈ N.components.part i}, G.Walk u.1 v.1
  inside : ∀ i u v, (path i u v).vertices ⊆ (↑(N.components.part i) : Set V)
  coverage : ∀ i u v,
    N.componentEndpointWeight i u.1 + multisetCost N.arcCost (path i u v).counts +
      N.componentEndpointWeight i v.1 = N.componentCoverage i (path i u v).vertices
  diameter : Fin N.components.count → ℝ
  upper : ∀ i u v,
    N.componentEndpointWeight i u.1 + multisetCost N.arcCost (path i u v).counts +
      N.componentEndpointWeight i v.1 ≤ diameter i
  attained : ∀ i, ∃ u v,
    N.componentEndpointWeight i u.1 + multisetCost N.arcCost (path i u v).counts +
      N.componentEndpointWeight i v.1 = diameter i

namespace ComponentRoutes

variable {N} (R : N.ComponentRoutes)

theorem diameter_bounds (i : Fin N.components.count) :
    0 ≤ R.diameter i ∧ R.diameter i ≤ N.componentMass i := by
  obtain ⟨u, v, hv⟩ := R.attained i
  rw [R.coverage] at hv
  simpa [hv] using N.componentCoverage_bounds i (R.path i u v).vertices

theorem sum_diameter_bounds :
    0 ≤ (∑ i, R.diameter i) ∧ (∑ i, R.diameter i) ≤ N.mass := by
  exact Network.sum_diameter_bounds _ _ R.diameter_bounds N.component_mass_sum

/-- Extend the finite component budget only to use the rank-induction API. -/
def rankDiameter (j : ℕ) : ℝ := if h : j < N.components.count then R.diameter ⟨j, h⟩ else 0

@[simp] theorem rankDiameter_val (i : Fin N.components.count) :
    R.rankDiameter i.val = R.diameter i := by simp [rankDiameter]

theorem rankDiameter_sum :
    (∑ j ∈ Finset.Ico (N.components.rank s).val ((N.components.rank t).val + 1),
      R.rankDiameter j) = ∑ i, R.diameter i := by
  rw [N.components.first, N.components.last]
  simpa [rankDiameter] using (Finset.sum_fin_eq_sum_range R.diameter).symm

/-- A fixed path between two ports has its price paid by one component
allowance, after subtracting its two nonnegative endpoint charges. -/
theorem connector (x y : V) (h : N.components.rank x = N.components.rank y) :
    ∃ P : G.Walk x y, multisetCost N.arcCost P.counts ≤
      R.diameter (N.components.rank x) - N.componentEndpointWeight (N.components.rank x) x -
        N.componentEndpointWeight (N.components.rank y) y := by
  let u : {v // v ∈ N.components.part (N.components.rank x)} := ⟨x, by simp⟩
  let v : {v // v ∈ N.components.part (N.components.rank x)} := ⟨y, by simp [h]⟩
  refine ⟨R.path _ u v, ?_⟩
  have hc := R.upper _ u v
  dsimp [u, v] at hc ⊢
  have he : N.componentEndpointWeight (N.components.rank y) y =
      N.componentEndpointWeight (N.components.rank x) y := congrArg (fun i => N.componentEndpointWeight i y) h.symm
  linarith

/-- The first initial walk retains both source paths and pays at most one
fixed-path diameter in each component. -/
theorem keep_walk :
    ∃ Q : G.Walk s t, N.P1.vertices ∪ N.P2.vertices ⊆ Q.vertices ∧
      multisetCost N.arcCost Q.counts ≤
        multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts +
          ∑ i, R.diameter i ∧
      multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts ≤
        ∑ i, N.componentCoverage i Q.vertices := by
  obtain ⟨Q, hQ, hcost⟩ := Walk.keep_two_paths N.arcCost R.rankDiameter N.arcCost_nonneg
    (rank := fun v => (N.components.rank v).val) (by
      intro a
      rcases N.components.adjacent a with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr h) (by
      intro x y h
      obtain ⟨P, hP⟩ := R.connector x y (Fin.ext h)
      refine ⟨P, ?_⟩
      rw [R.rankDiameter_val]
      linarith [N.componentEndpointWeight_nonneg (N.components.rank x) x,
        N.componentEndpointWeight_nonneg (N.components.rank y) y]) N.P1 N.P2
  rw [R.rankDiameter_sum] at hcost
  exact ⟨Q, hQ, hcost, N.two_cost_le_retained_coverage Q hQ⟩

/-- A second initial walk retains a maximum-coverage fixed path in each
component. Full boundary-arc costs cancel against the endpoint credits. -/
theorem most_walk :
    ∃ Q : G.Walk s t, multisetCost N.arcCost Q.counts ≤ 3 * (∑ i, R.diameter i) ∧
      (∑ i, R.diameter i) ≤ ∑ i, N.componentCoverage i Q.vertices := by
  choose u v hmax using R.attained
  let middle (i : Fin N.components.count) := R.path i (u i) (v i)
  let e (z : V) := N.componentEndpointWeight (N.components.rank z) z
  let dv (z : V) := R.diameter (N.components.rank z)
  let kept (j : ℕ) : Set V := if h : j < N.components.count then (middle ⟨j, h⟩).vertices else ∅
  have hu (i : Fin N.components.count) : N.components.rank (u i).1 = i :=
    (N.components.mem_part i _).mp (u i).2
  have hv (i : Fin N.components.count) : N.components.rank (v i).1 = i :=
    (N.components.mem_part i _).mp (v i).2
  have hc : ∀ x y, (N.components.rank x).val = (N.components.rank y).val →
      ∃ P : G.Walk x y, multisetCost N.arcCost P.counts ≤ dv x - e x - e y := by
    intro x y h
    exact R.connector x y (Fin.ext h)
  have hsupply : ∀ x y, (N.components.rank x).val = (N.components.rank y).val →
      ∃ P : G.Walk x y, kept (N.components.rank x).val ⊆ P.vertices ∧
        multisetCost N.arcCost P.counts ≤
          3 * R.rankDiameter (N.components.rank x).val - e x - e y := by
    intro x y hxy
    let i := N.components.rank x
    have hprice : multisetCost N.arcCost (middle i).counts ≤ dv (u i).1 - e (u i).1 - e (v i).1 := by
      have hh := R.upper i (u i) (v i)
      simp only [dv, e, hu, hv]
      dsimp only [middle]
      linarith
    obtain ⟨Q, hQ, hcost⟩ := Walk.through_path (x := x) (y := y) (rank := fun z => (N.components.rank z).val)
      N.arcCost dv e (fun z => N.componentEndpointWeight_nonneg _ z)
      (fun z z' hh => congrArg R.diameter (Fin.ext hh)) hc (middle i)
      (by rw [hu, hv]) hprice (by rw [hu]) (by rw [hu]; exact hxy.symm)
    refine ⟨Q, ?_, ?_⟩
    · simpa only [kept, dif_pos (N.components.rank x).isLt] using hQ
    · simpa only [dv, R.rankDiameter_val] using hcost
  obtain ⟨C, hC⟩ := N.P1.component_decomposition G (rank := fun z => (N.components.rank z).val)
    (by intro a _; rcases N.components.adjacent a with h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr h)
  obtain ⟨Q, hQ, hcost⟩ := C.replace_sections N.arcCost (fun j => 3 * R.rankDiameter j) e kept
    (by
      intro a h
      exact (N.boundary_arc_cost a (fun he => h (congrArg Fin.val he))).le)
    hsupply
  have hretain (i : Fin N.components.count) : (middle i).vertices ⊆ Q.vertices := by
    have hh := hQ i.val (by rw [N.components.first]; exact Nat.zero_le _)
      (by have hl := N.components.last; have hi := i.isLt; omega)
    simpa only [kept, dif_pos i.isLt] using hh
  refine ⟨Q, ?_, ?_⟩
  · rw [← Finset.mul_sum, R.rankDiameter_sum] at hcost
    have hs : e s = 0 := (N.componentEndpointWeight_terminals _).1
    have ht : e t = 0 := (N.componentEndpointWeight_terminals _).2
    simpa only [hs, ht, sub_zero] using hcost
  · apply Finset.sum_le_sum
    intro i _
    have heq : N.componentCoverage i (middle i).vertices = R.diameter i := by
      rw [← R.coverage]
      exact hmax i
    rw [← heq]
    exact N.componentCoverage_mono i (hretain i)

end ComponentRoutes
end PathNormalizedData
end
end ATSP.Network
