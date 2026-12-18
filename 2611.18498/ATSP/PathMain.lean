import ATSP.PathTransfer
import ATSP.RegionalAugmentation

/-! The main path existence and integrality statements, measured against the
original instance's path relaxation. The explicit external inputs are the
existing LP/flow/rounding/witness primitives, canonical paths, and the
standard path normalization. These statements do not assert running time. -/

open scoped BigOperators

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A]

/-- The path optimum is the infimum of costs of actual spanning source-to-sink
walks, including their arc multiplicities. -/
def pathValue (G : Network V A) (c : A → ℝ) (s t : V) : ℝ :=
  sInf {z | ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧ multisetCost c Q.counts = z}

omit [Fintype V] in
/-- Nonnegative costs make the actual feasible path LP value nonnegative. -/
theorem pathLPValue_nonneg (G : Network V A) (c : A → ℝ) (s t : V)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x) :
    0 ≤ G.pathLPValue c s t := by
  obtain ⟨x, hx⟩ := hfeas
  apply le_csInf (show {z | ∃ y, G.PathFeasible s t y ∧ cost c y = z}.Nonempty from
    ⟨cost c x, x, hx, rfl⟩)
  rintro z ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hc a) (hy.1 a))

omit [Fintype V] in
/-- Any positive additive slack in an LP-relative spanning-walk guarantee
implies the limiting integrality bound, including when the LP value is zero. -/
theorem path_integrality_of_approximation (G : Network V A) (c : A → ℝ) (s t : V)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x) {r : ℝ}
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
        multisetCost c Q.counts ≤ (r + ε) * G.pathLPValue c s t) :
    G.pathValue c s t ≤ r * G.pathLPValue c s t := by
  have hbdd : BddBelow {z | ∃ Q : G.Walk s t,
      (∀ v, v ∈ Q.vertices) ∧ multisetCost c Q.counts = z} := by
    refine ⟨0, ?_⟩
    rintro z ⟨Q, _, rfl⟩
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hc a) (by positivity))
  have hLP := pathLPValue_nonneg G c s t hc hfeas
  by_contra! h
  let ε := (G.pathValue c s t - r * G.pathLPValue c s t) / (G.pathLPValue c s t + 1)
  have hden : 0 < G.pathLPValue c s t + 1 := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hden
  have heq : ε * (G.pathLPValue c s t + 1) =
      G.pathValue c s t - r * G.pathLPValue c s t := div_mul_cancel₀ _ hden.ne'
  obtain ⟨Q, hspan, hcost⟩ := happrox ε hε
  have hmin : G.pathValue c s t ≤ multisetCost c Q.counts :=
    csInf_le hbdd ⟨Q, hspan, rfl⟩
  nlinarith

/-- The main LP-relative path guarantee. The rational regional factor lies
strictly above the limit and within the requested additive slack. -/
theorem path_approximation_near_limit
    (transportLP : TransportationLP) (coverLP : CoverLinearProgramming)
    (maxflow : CoverMaxFlow) (rounding : BoundedCirculationRounding)
    (witness : LaminarWitnessExistence) (paths : LaminarPathExistence)
    (normalization : PathNormalizationExistence)
    (G : Network V A) (c : A → ℝ) (s t : V) (hst : s ≠ t)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ (limitingRatio + ε) * G.pathLPValue c s t := by
  obtain ⟨ρ, hlo, hhi, regional⟩ := main_regional_augmentation_near_limit
    transportLP coverLP maxflow rounding witness paths hε
  have hlim : 10 < limitingRatio := by
    unfold limitingRatio
    linarith [limiting_q_gt_eight]
  obtain ⟨Q, hspan, hcost⟩ := path_transfer normalization (κ := 2) (by norm_num)
    (by linarith) regional G c s t hst hc hfeas
  rw [path_transfer_eq_of_limiting_le hlo.le] at hcost
  exact ⟨Q, hspan, hcost.trans
    (mul_le_mul_of_nonneg_right hhi.le (pathLPValue_nonneg G c s t hc hfeas))⟩

/-- The limiting integrality ratio for asymmetric source-to-sink path TSP,
with all external mathematical inputs explicit and no positive-LP premise. -/
theorem path_integrality_ratio
    (transportLP : TransportationLP) (coverLP : CoverLinearProgramming)
    (maxflow : CoverMaxFlow) (rounding : BoundedCirculationRounding)
    (witness : LaminarWitnessExistence) (paths : LaminarPathExistence)
    (normalization : PathNormalizationExistence)
    (G : Network V A) (c : A → ℝ) (s t : V) (hst : s ≠ t)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x) :
    G.pathValue c s t ≤ limitingRatio * G.pathLPValue c s t := by
  apply path_integrality_of_approximation G c s t hc hfeas
  intro ε hε
  exact path_approximation_near_limit transportLP coverLP maxflow rounding witness paths
    normalization G c s t hst hc hfeas hε

end
end ATSP.Network
