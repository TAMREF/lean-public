import ATSP.PathTransfer
import ATSP.RegionalAugmentation
import ATSP.PathMain

/-! Original-instance consequences of the new two-walk transfer using only
the classical vertebrate-pair reduction. The improved vertebrate-pair theorem
is kept as a separate explicit input, as are the standard and refined prior
recursive theorems. These statements assert existence and cost, not runtime.
-/

open scoped BigOperators
open Classical

namespace ATSP

noncomputable section

/-- The limiting coefficient from the classical refined vertebrate-pair
reduction, distinct from the smaller `limitingRatio` of the new augmentation. -/
def classicalPathRatio : ℝ := 7 + Real.sqrt 2 + Real.sqrt (25 + 10 * Real.sqrt 2)

theorem classical_path_ratio_gt_thirteen : 13 < classicalPathRatio := by
  have hs : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have ht : 5 < Real.sqrt (25 + 10 * Real.sqrt 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold classicalPathRatio
  linarith

/-- The classical root is strictly larger than the new main coefficient. -/
theorem limiting_ratio_lt_classical_path_ratio : limitingRatio < classicalPathRatio := by
  have hs : Real.sqrt (15 + 6 * Real.sqrt 2) ≤ Real.sqrt (25 + 10 * Real.sqrt 2) :=
    Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg 2])
  rw [limiting_ratio_formula]
  unfold classicalPathRatio
  linarith

theorem classical_path_ratio_gt_threshold :
    (15 + Real.sqrt 73) / 2 < classicalPathRatio := by
  have hs : Real.sqrt 73 < 9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith [classical_path_ratio_gt_thirteen]

/-- This is the larger root of the refined classical parameter equation
at the limiting singleton coefficient `4 + 2 sqrt 2`. -/
theorem classical_path_ratio_equation :
    classicalPathRatio ^ 2 - (14 + 2 * Real.sqrt 2) * classicalPathRatio +
      (26 + 4 * Real.sqrt 2) = 0 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt (25 + 10 * Real.sqrt 2)) ^ 2 = 25 + 10 * Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  unfold classicalPathRatio
  nlinarith

/-- Moving strictly above the classical root leaves a positive interval of
singleton coefficients allowed by the refined recursive reduction. -/
theorem classical_path_ratio_slack {ρ : ℝ} (hρ : classicalPathRatio < ρ) :
    4 + 2 * Real.sqrt 2 < ρ - 8 + 2 / (ρ - 2) := by
  have hden : 0 < ρ - 2 := by linarith [classical_path_ratio_gt_thirteen]
  have ht : 0 < Real.sqrt (25 + 10 * Real.sqrt 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum : 0 < ρ + classicalPathRatio - (14 + 2 * Real.sqrt 2) := by
    have hr : 0 < 2 * classicalPathRatio - (14 + 2 * Real.sqrt 2) := by
      unfold classicalPathRatio
      linarith
    linarith
  have hp := mul_pos (sub_pos.mpr hρ) hsum
  have heq := classical_path_ratio_equation
  have hfrac : 4 + 2 * Real.sqrt 2 - (ρ - 8) < 2 / (ρ - 2) :=
    (lt_div_iff₀ hden).mpr (by nlinarith)
  linarith

/-- Rational coefficients can approach the larger classical root while
retaining strict room for Vygen's singleton coefficient. -/
theorem classical_path_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ η : ℚ,
      classicalPathRatio < (ρ : ℝ) ∧ (ρ : ℝ) < classicalPathRatio + ε ∧
      4 + 2 * Real.sqrt 2 < (η : ℝ) ∧
      3 * (2 : ℝ) + (η : ℝ) + 2 - 2 / ((ρ : ℝ) - 2) ≤ (ρ : ℝ) ∧
      pathTransferFactor 2 (ρ : ℝ) = (ρ : ℝ) := by
  obtain ⟨ρ, hlo, hhi⟩ := exists_rat_btwn (show classicalPathRatio < classicalPathRatio + ε by linarith)
  obtain ⟨η, hηlo, hηhi⟩ := exists_rat_btwn (classical_path_ratio_slack hlo)
  refine ⟨ρ, η, hlo, hhi, hηlo, by linarith, ?_⟩
  exact (path_transfer_two_eq_tour_iff (by linarith [classical_path_ratio_gt_thirteen])).mpr
    (classical_path_ratio_gt_threshold.le.trans hlo.le)

namespace Network

variable {V A : Type} [Fintype V] [Fintype A]

/-- The standard vertebrate-pair guarantee gives the established original
instance tour coefficient through the proved regional tour implication. -/
theorem standard_vertebrate_tour {κ η : ℝ}
    (source : TV25StandardRecursiveInput) (hκ : 1 ≤ κ) (hη : 0 ≤ η)
    (vp : VertebratePairGuarantee κ η) [Nonempty V]
    (G : Network V A) (c : A → ℝ) (reduction : G.StronglyLaminarReduction c) :
    ∃ F : A → ℕ, G.Tour F ∧
      multisetCost c F ≤ (3 * κ + η + 2) * G.subtourValue c := by
  exact regional_augmentation_original_tour
    (standard_regional_augmentation source (by linarith) hη vp) hκ (by linarith) G c reduction

/-- Theorem 7.1 on the original graph: the full two-walk path factor follows
from an actual vertebrate-pair guarantee and the faithful prior recursive input. -/
theorem standard_vertebrate_path_transfer (normalization : PathNormalizationExistence)
    (source : TV25StandardRecursiveInput) {κ η : ℝ} (hκ : 1 ≤ κ) (hη : 0 ≤ η)
    (vp : VertebratePairGuarantee κ η)
    (G : Network V A) (c : A → ℝ) (s t : V) (hst : s ≠ t)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤
        max (3 * κ + η + 2) (4 * κ + 5 - (4 * κ + 4) / (2 * κ + η + 2)) *
          G.pathLPValue c s t := by
  have h := path_transfer normalization hκ (show 3 * κ + 2 ≤ 3 * κ + η + 2 by linarith)
    (standard_regional_augmentation source (by linarith) hη vp) G c s t hst hc hfeas
  simpa only [path_transfer_vertebrate_formula] using h

/-- The refined recursive estimate is composed with the same proved
original-graph path transfer. The transfer's coefficient domain remains explicit. -/
theorem refined_vertebrate_path_transfer (normalization : PathNormalizationExistence)
    (source : TV25RefinedRecursiveInput) {κ η ρ : ℝ}
    (hκ : 1 ≤ κ) (hη : 0 ≤ η) (hρ : 3 * κ + 2 ≤ ρ)
    (hcondition : 3 * κ + η + 2 - 2 / (ρ - κ) ≤ ρ)
    (vp : VertebratePairGuarantee κ η)
    (G : Network V A) (c : A → ℝ) (s t : V) (hst : s ≠ t)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ pathTransferFactor κ ρ * G.pathLPValue c s t := by
  exact path_transfer normalization hκ hρ
    (refined_regional_augmentation source (by linarith) hη (by linarith) hcondition vp)
    G c s t hst hc hfeas

/-- Theorem 3 of Vygen (2026), https://arxiv.org/html/2603.14334v1#S2.SS1,
expressed in the standard vertebrate-pair parameters by eta = alpha + 1.
It supplies only the vertebrate-pair guarantee, not a path or refined reduction. -/
def Vyg26VertebrateInput : Prop :=
  ∀ η : ℝ, 4 + 2 * Real.sqrt 2 < η → VertebratePairGuarantee 2 η

/-- Corollary 7.4's larger classical coefficient, with arbitrary positive
slack, on the original path instance. Every reduction premise remains explicit. -/
theorem classical_path_approximation (normalization : PathNormalizationExistence)
    (source : TV25RefinedRecursiveInput) (vygen : Vyg26VertebrateInput)
    (G : Network V A) (c : A → ℝ) (s t : V) (hst : s ≠ t)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ (classicalPathRatio + ε) * G.pathLPValue c s t := by
  obtain ⟨ρ, η, hlo, hhi, hη, hcondition, hfactor⟩ := classical_path_parameters hε
  have hρ : 8 ≤ (ρ : ℝ) := by linarith [classical_path_ratio_gt_thirteen]
  have hη0 : 0 ≤ (η : ℝ) := by linarith [Real.sqrt_nonneg 2]
  obtain ⟨Q, hspan, hcost⟩ := refined_vertebrate_path_transfer normalization source
    (by norm_num : (1 : ℝ) ≤ 2) hη0 (by norm_num at hρ ⊢; exact hρ) hcondition
    (vygen η hη) G c s t hst hc hfeas
  rw [hfactor] at hcost
  have hLP := pathLPValue_nonneg G c s t hc hfeas
  exact ⟨Q, hspan, hcost.trans (mul_le_mul_of_nonneg_right hhi.le hLP)⟩


/-- The infimum of the original spanning-walk costs satisfies the classical
limiting LP bound. This follows from the proved positive-slack approximations. -/
theorem classical_path_integrality (normalization : PathNormalizationExistence)
    (source : TV25RefinedRecursiveInput) (vygen : Vyg26VertebrateInput)
    (G : Network V A) (c : A → ℝ) (s t : V) (hst : s ≠ t)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x) :
    G.pathValue c s t ≤ classicalPathRatio * G.pathLPValue c s t := by
  apply path_integrality_of_approximation G c s t hc hfeas
  intro ε hε
  exact classical_path_approximation normalization source vygen G c s t hst hc hfeas hε

end Network
end
end ATSP
