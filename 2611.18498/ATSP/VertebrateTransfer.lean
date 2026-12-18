import ATSP.LaminarRegions
import ATSP.PathDualAccounting
import ATSP.BoundaryRestriction
import ATSP.LaminarReweighting

/-!
The classical vertebrate-pair interfaces and their parameter adapters.
The external inputs below are existence-level consequences of Traub--Vygen,
Approximation Algorithms for Traveling Salesman Problems (2025): Definition
7.7, Lemmas 7.5 and 7.13, and Exercises 7.5--7.6. The source is available at
https://www.or.uni-bonn.de/tspbook/book.pdf (printed pages 139, 141, 148, 158).

The source chooses its nice paths globally before the recursive calls. The
external recursive inputs therefore return one fixed simple family; they do
not assert the old theorem for every region-indexed family of walks. The new
regional interface does not impose simplicity on other proofs supplying it.
Polynomial running time is outside these existence-level contracts.
-/

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- The extra condition distinguishing a vertebrate pair from an arbitrary
partial backbone: every nonsingleton positive laminar set is visited. -/
def IsVertebratePair (D : G.StronglyLaminar) (B : G.Backbone) : Prop :=
  ∀ L ∈ D.family, 2 ≤ L.card → ((↑L : Set V) ∩ B.vertices).Nonempty

/-- The uncovered singleton term in the standard vertebrate-pair guarantee. -/
def StronglyLaminar.uncoveredSingletonMass (D : G.StronglyLaminar) (B : G.Backbone) : ℝ :=
  ∑ v, if ({v} : Finset V) ∈ D.family ∧ v ∉ B.vertices then 2 * D.weight {v} else 0

/-- Definition 7.7's existence guarantee on actual vertebrate pairs. The
backbone is paid separately, and the output is a multiset completing it. -/
def VertebratePairGuarantee (κ η : ℝ) : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (G : Network V A)
    (D : G.StronglyLaminar) (B : G.Backbone), G.IsVertebratePair D B →
    ∃ F : A → ℕ, G.Tour (B.arcs + F) ∧
      multisetCost (D.arcCost G) F ≤ κ * G.subtourValue (D.arcCost G) +
        η * D.uncoveredSingletonMass G B

/-- One fixed family is chosen before any region, backbone, or diameter
upper bound. This is the interface consumed by the new two-walk transfer. -/
def RegionalAugmentationBound (κ ρ : ℝ) : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (G : Network V A) (D : G.StronglyLaminar),
    ∃ P : G.LaminarPaths D.family,
      ∀ (W : G.LaminarRegion D) (B : G.Backbone),
        ((↑W.1 : Set V) ∩ B.vertices).Nonempty →
        ∀ d : ℝ, 0 ≤ d → (∀ u v, P.augmentedCost G D W u v ≤ d) →
        ∃ F : A → ℕ, G.Augments (↑W.1 : Set V) B F ∧
          multisetCost (D.arcCost G) F ≤ ρ * D.regionVolume G W.1 + κ * d -
            (ρ - κ) * D.regionCoverage G W.1 B

/-- The source's nice paths have no repeated vertex. -/
def LaminarPaths.Simple (D : G.StronglyLaminar) (P : G.LaminarPaths D.family) : Prop :=
  ∀ W u v, (P.path W u v).vertexList.Nodup

/-- The missed proper-descendant sum appearing in Lemma 7.13. -/
def StronglyLaminar.missedMass (D : G.StronglyLaminar) (W : Finset V) (B : G.Backbone) : ℝ :=
  ∑ L ∈ ATSP.descendants D.family W,
    if ¬ ((↑L : Set V) ∩ B.vertices).Nonempty then 2 * D.weight L else 0

omit [Fintype V] in
theorem StronglyLaminar.missedMass_eq (D : G.StronglyLaminar) (W : Finset V) (B : G.Backbone) :
    D.missedMass G W B = D.regionVolume G W - D.regionCoverage G W B := by
  unfold StronglyLaminar.missedMass StronglyLaminar.regionVolume ATSP.volume
    StronglyLaminar.regionCoverage
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro L _
  by_cases h : ((↑L : Set V) ∩ B.vertices).Nonempty <;> simp [h]

omit [Fintype V] in
theorem StronglyLaminar.missedMass_nonneg (D : G.StronglyLaminar) (W : Finset V) (B : G.Backbone) :
    0 ≤ D.missedMass G W B := by
  apply Finset.sum_nonneg
  intro L hL
  split
  · exact mul_nonneg (by norm_num) (D.positive L (Finset.mem_filter.mp hL).1).le
  · exact le_rfl

/-- The internal form of the prior regional bound, for the simple fixed family
chosen by the source. Its diameter is an attained maximum of actual paths.
The inherited backbone only has to meet the region. -/
def PriorRegionalCompletion (κ β : ℝ) : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (G : Network V A) (D : G.StronglyLaminar),
    ∃ P : G.LaminarPaths D.family, P.Simple G D ∧
      ∀ (W : G.LaminarRegion D) (B : G.Backbone),
        ((↑W.1 : Set V) ∩ B.vertices).Nonempty →
        ∀ d : ℝ, (∃ u v, P.augmentedCost G D W u v = d) →
          (∀ u v, P.augmentedCost G D W u v ≤ d) →
          ∃ F : A → ℕ, G.Augments (↑W.1 : Set V) B F ∧
            multisetCost (D.arcCost G) F ≤ κ * d + κ * D.regionVolume G W.1 +
              β * D.missedMass G W.1 B

/-- The published regional conclusion, before imposing internal support.
The source fixes its nice paths from the graph and laminar family, so that
choice precedes every assignment of positive dual weights. -/
def PriorRegionalTourBound (κ β : ℝ) : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (G : Network V A) (D : G.StronglyLaminar),
    ∃ P : G.LaminarPaths D.family, P.Simple G D ∧
      ∀ (weight : Finset V → ℝ) (positive : ∀ L ∈ D.family, 0 < weight L),
        let Dy : G.StronglyLaminar := { D with weight := weight, positive := positive }
        ∀ (W : G.LaminarRegion Dy) (B : G.Backbone),
          ((↑W.1 : Set V) ∩ B.vertices).Nonempty →
          ∀ d : ℝ, (∃ u v, P.augmentedCost G Dy W u v = d) →
            (∀ u v, P.augmentedCost G Dy W u v ≤ d) →
            ∃ F : A → ℕ, G.Balanced F ∧
              (∀ v ∈ (↑W.1 : Set V), G.weakReach (B.arcs + F) B.root v) ∧
              multisetCost (Dy.arcCost G) F ≤ κ * d + κ * Dy.regionVolume G W.1 +
                β * Dy.missedMass G W.1 B

/-- TV25 Lemma 7.13: regional completion and its cost bound. -/
def TV25StandardRecursiveInput : Prop :=
  ∀ κ η : ℝ, 0 ≤ κ → 0 ≤ η → VertebratePairGuarantee κ η →
    PriorRegionalTourBound κ (2 * κ + η + 2)

/-- TV25 Exercises 7.5--7.6, with the original delta condition. -/
def TV25RefinedRecursiveInput : Prop :=
  ∀ κ η δ : ℝ, 0 ≤ κ → 0 ≤ η → 0 < δ → δ < 1 →
    (2 * κ + η + 1 - δ) * δ ≤ 2 - δ → VertebratePairGuarantee κ η →
    PriorRegionalTourBound κ (2 * κ + η + 2 - δ)

/-- The own-region weight can exceed the output budget without changing any
proper-descendant term. Restricting the resulting addition gives the internal
augmentation used by the tour and path transfer. -/
theorem PriorRegionalTourBound.to_completion {κ β : ℝ}
    (source : PriorRegionalTourBound κ β) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    PriorRegionalCompletion κ β := by
  intro V A _ _ G D
  obtain ⟨P, hP, hsource⟩ := source G D
  refine ⟨P, hP, ?_⟩
  intro W B hmeet d hattained hmax
  have hd : 0 ≤ d := by
    obtain ⟨u, v, rfl⟩ := hattained
    unfold LaminarPaths.augmentedCost
    have hc : 0 ≤ multisetCost (D.arcCost G) (P.path W u v).counts :=
      Finset.sum_nonneg fun a _ => mul_nonneg (D.arcCost_nonneg G a) (Nat.cast_nonneg _)
    linarith [D.endpointWeight_nonneg G W.1 u.1, D.endpointWeight_nonneg G W.1 v.1]
  let R := κ * d + κ * D.regionVolume G W.1 + β * D.missedMass G W.1 B
  have hR : 0 ≤ R := add_nonneg
    (add_nonneg (mul_nonneg hκ hd) (mul_nonneg hκ (D.volume_nonneg G W.1)))
    (mul_nonneg hβ (D.missedMass_nonneg G W.1 B))
  rcases W.2 with hW | hW
  · let D' := D.increaseRegionWeight G W.1 (R + 1) (by linarith)
    have hpath (u v) : P.augmentedCost G D' W u v = P.augmentedCost G D W u v :=
      P.augmentedCost_increaseRegionWeight G D W (R + 1) (by linarith) u v
    have hattained' : ∃ u v, P.augmentedCost G D' W u v = d := by
      obtain ⟨u, v, h⟩ := hattained
      exact ⟨u, v, (hpath u v).trans h⟩
    have hmax' : ∀ u v, P.augmentedCost G D' W u v ≤ d := by
      intro u v
      rw [hpath]
      exact hmax u v
    obtain ⟨F, hF, hspan, hcost⟩ :=
      hsource D'.weight D'.positive W B hmeet d hattained' hmax'
    change multisetCost (D'.arcCost G) F ≤
      κ * d + κ * D'.regionVolume G W.1 + β * D'.missedMass G W.1 B at hcost
    have hmiss : D'.missedMass G W.1 B = D.missedMass G W.1 B := by
      simp [StronglyLaminar.missedMass_eq, D']
    have hcostR : multisetCost (D'.arcCost G) F ≤ R := by
      simpa only [hmiss, D', StronglyLaminar.increaseRegionWeight_regionVolume] using hcost
    have hcross := D.increaseRegionWeight_no_crossing G W.1 hW R hR F hcostR
    have hsame (a) (ha : 0 < F a) : G.tail a ∈ (↑W.1 : Set V) ↔ G.head a ∈ (↑W.1 : Set V) := by
      have h := hcross a ha
      simp only [enters, Set.mem_compl_iff] at h
      tauto
    refine ⟨G.restrictArcs (↑W.1 : Set V) F, G.augments_restrictArcs B hF hsame hspan, ?_⟩
    calc
      multisetCost (D.arcCost G) (G.restrictArcs (↑W.1 : Set V) F) =
          multisetCost (D'.arcCost G) (G.restrictArcs (↑W.1 : Set V) F) :=
        (D.increaseRegionWeight_multisetCost_eq_of_inside G W.1 (R + 1) (by linarith) _
          (G.inside_restrictArcs _ _)).symm
      _ ≤ multisetCost (D'.arcCost G) F :=
        G.multisetCost_restrictArcs_le _ _ (D'.arcCost_nonneg G)
      _ ≤ R := hcostR
  · obtain ⟨F, hF, hspan, hcost⟩ :=
      hsource D.weight D.positive W B hmeet d hattained hmax
    refine ⟨F, ⟨hF, ?_, hspan⟩, hcost⟩
    intro a _
    simp [hW]

/-- An attained diameter is no larger than any supplied upper bound.
Increasing the mass coefficient is safe because only missed mass increases. -/
theorem PriorRegionalCompletion.to_regional {κ β ρ : ℝ}
    (prior : PriorRegionalCompletion κ β) (hκ : 0 ≤ κ) (hρ : κ + β ≤ ρ) :
    RegionalAugmentationBound κ ρ := by
  intro V A _ _ G D
  obtain ⟨P, _, hprior⟩ := prior G D
  refine ⟨P, ?_⟩
  intro W B hmeet d _ hd
  obtain ⟨v, hv, hvB⟩ := hmeet
  obtain ⟨d₀, _, hattained, hmax, _, _, _, _, _⟩ := P.diameter_seed G D W ⟨v, hv⟩
  obtain ⟨F, hF, hcost⟩ := hprior W B ⟨v, hv, hvB⟩ d₀ hattained hmax
  have hdle : d₀ ≤ d := by
    obtain ⟨u, v, rfl⟩ := hattained
    exact hd u v
  have hdiam := mul_le_mul_of_nonneg_left hdle hκ
  have hmiss := mul_le_mul_of_nonneg_right hρ (D.missedMass_nonneg G W.1 B)
  rw [D.missedMass_eq G W.1 B] at hcost hmiss
  refine ⟨F, hF, ?_⟩
  nlinarith

/-- The standard recursive estimate gives the common regional bound with
rho equal to the established tour coefficient. -/
theorem standard_regional_augmentation {κ η : ℝ}
    (source : TV25StandardRecursiveInput) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (vp : VertebratePairGuarantee κ η) :
    RegionalAugmentationBound κ (3 * κ + η + 2) := by
  apply PriorRegionalCompletion.to_regional
    (PriorRegionalTourBound.to_completion (source κ η hκ hη vp) hκ (by linarith)) hκ
  linarith

/-- The paper's rho condition implies precisely the source's delta
condition after setting delta to two divided by rho minus kappa. -/
theorem refined_delta_parameters {κ η ρ : ℝ}
    (hgap : κ + 2 < ρ) (hρ : 3 * κ + η + 2 - 2 / (ρ - κ) ≤ ρ) :
    0 < 2 / (ρ - κ) ∧ 2 / (ρ - κ) < 1 ∧
      (2 * κ + η + 1 - 2 / (ρ - κ)) * (2 / (ρ - κ)) ≤ 2 - 2 / (ρ - κ) ∧
      κ + (2 * κ + η + 2 - 2 / (ρ - κ)) ≤ ρ := by
  have hpos : 0 < ρ - κ := by linarith
  have hδ : 0 < 2 / (ρ - κ) := div_pos (by norm_num) hpos
  have hlt : 2 / (ρ - κ) < 1 := (div_lt_one hpos).mpr (by linarith)
  have heq : (ρ - κ) * (2 / (ρ - κ)) = 2 := by field_simp
  have hb : 2 * κ + η + 2 - 2 / (ρ - κ) ≤ ρ - κ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hb hδ.le
  refine ⟨hδ, hlt, ?_, ?_⟩ <;> nlinarith

/-- The refined delta theorem supplies the same regional interface under
the paper's rho condition; the parameter change is proved here. -/
theorem refined_regional_augmentation {κ η ρ : ℝ}
    (source : TV25RefinedRecursiveInput) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hgap : κ + 2 < ρ) (hρ : 3 * κ + η + 2 - 2 / (ρ - κ) ≤ ρ)
    (vp : VertebratePairGuarantee κ η) : RegionalAugmentationBound κ ρ := by
  obtain ⟨hδ, hδone, hcondition, hcoeff⟩ := refined_delta_parameters hgap hρ
  exact PriorRegionalCompletion.to_regional
    (PriorRegionalTourBound.to_completion
      (source κ η (2 / (ρ - κ)) hκ hη hδ hδone hcondition vp)
      hκ (by linarith)) hκ hcoeff

end
end ATSP.Network
