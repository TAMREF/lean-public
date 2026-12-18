import ATSP.Paper
import ATSP.VertebrateTransfer

/-! The common regional interface is supplied by the new augmentation proof,
with the existing explicit LP, flow, rounding, witness, and nice-path inputs.
The same interface also gives the tour bound by completing a maximum-diameter
seed. No path-transfer conclusion is used here. -/

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

/-- Choose one fixed nice-path family, then apply the proved augmentation
bound for every region, inherited backbone, and valid diameter upper bound. -/
theorem main_regional_augmentation
    (transportLP : TransportationLP) (coverLP : CoverLinearProgramming)
    (maxflow : CoverMaxFlow) (rounding : BoundedCirculationRounding)
    (witness : LaminarWitnessExistence) (paths : LaminarPathExistence)
    (ρ γ δ : ℝ) (hρ : 10 ≤ ρ) (hγ : 1 < γ) (hδ : 0 < δ) (hδone : δ < 1)
    (hthreshold : 1 / ((γ - 1) * (3 / 4)) ≤ 1)
    (hcost : mergingCoefficient γ δ (3 / 4) + 6 + 4 / (ρ - 3) ≤ ρ) :
    RegionalAugmentationBound 2 ρ := by
  intro V A _ _ G D
  obtain ⟨P⟩ := paths G D
  refine ⟨P, ?_⟩
  intro W B hmeet d hd hpaths
  exact (P.paper_transfer_input G D transportLP coverLP maxflow rounding witness
    ρ γ δ hρ hγ hδ hδone hthreshold hcost W B hmeet d hd hpaths).2

/-- Rational parameter choices give a regional coefficient strictly above
the limit and below any prescribed positive additive slack. -/
theorem main_regional_augmentation_near_limit
    (transportLP : TransportationLP) (coverLP : CoverLinearProgramming)
    (maxflow : CoverMaxFlow) (rounding : BoundedCirculationRounding)
    (witness : LaminarWitnessExistence) (paths : LaminarPathExistence)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℚ, limitingRatio < (ρ : ℝ) ∧ (ρ : ℝ) < limitingRatio + ε ∧
      RegionalAugmentationBound 2 (ρ : ℝ) := by
  obtain ⟨q, γ, δ, hγ, hδ, hδone, hthreshold, hp, hlo, hhi⟩ :=
    rational_parameters_near_limit_above hε
  let ρ : ℚ := 2 + q
  have hρeq : (ρ : ℝ) = 2 + (q : ℝ) := by simp [ρ]
  have hlo' : limitingRatio < (ρ : ℝ) := by simpa [hρeq] using hlo
  have hhi' : (ρ : ℝ) < limitingRatio + ε := by simpa [hρeq] using hhi
  have hρ : 10 ≤ (ρ : ℝ) := by
    have hlim : 10 < limitingRatio := by unfold limitingRatio; linarith [limiting_q_gt_eight]
    linarith
  have hcost : mergingCoefficient γ δ (3 / 4) + 6 + 4 / ((ρ : ℝ) - 3) ≤ (ρ : ℝ) := by
    have h := hp.delta_nonneg
    change 0 ≤ (q : ℝ) - mergingCoefficient γ δ (3 / 4) -
      4 * (1 + 1 / ((q : ℝ) - 1)) at h
    rw [hρeq, show 2 + (q : ℝ) - 3 = (q : ℝ) - 1 by ring,
      show 4 / ((q : ℝ) - 1) = 4 * (1 / ((q : ℝ) - 1)) by ring]
    linarith
  exact ⟨ρ, hlo', hhi', main_regional_augmentation transportLP coverLP maxflow rounding witness
    paths ρ γ δ hρ hγ hδ hδone hthreshold hcost⟩

/-- A maximum-diameter seed costs at most twice its covered mass. The
regional refund pays for the seed and its diameter term at the root. -/
theorem regional_augmentation_tour {κ ρ : ℝ}
    (bound : RegionalAugmentationBound κ ρ) (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ)
    {V A : Type} [Fintype V] [Fintype A] [Nonempty V]
    (G : Network V A) (D : G.StronglyLaminar) :
    ∃ F : A → ℕ, G.Tour F ∧
      multisetCost (D.arcCost G) F ≤ ρ * D.regionVolume G Finset.univ := by
  obtain ⟨P, augment⟩ := bound G D
  let W : G.LaminarRegion D := ⟨Finset.univ, Or.inr rfl⟩
  obtain ⟨d, B, _, hmax, hd, _, _, hseed, hcover⟩ :=
    P.diameter_seed G D W Finset.univ_nonempty
  have hmeet : ((↑W.1 : Set V) ∩ B.vertices).Nonempty :=
    ⟨B.root, by simp [W], Or.inl rfl⟩
  obtain ⟨F, hF, hcost⟩ := augment W B hmeet d hd hmax
  have hTour : G.Tour (B.arcs + F) := by
    have ht := Backbone.augment_family_tour G B ({()} : Finset Unit)
      (fun _ => (↑W.1 : Set V)) (fun _ => F) (fun _ _ => hF) (by
        intro v
        exact Or.inr ⟨(), by simp, by simp [W]⟩)
    simpa using ht
  refine ⟨B.arcs + F, hTour, ?_⟩
  rw [multisetCost_add]
  have hrefund := mul_le_mul_of_nonneg_left hcover (show 0 ≤ ρ - κ by linarith)
  have hdiam := mul_nonpos_of_nonpos_of_nonneg (show 2 * κ + 2 - ρ ≤ 0 by linarith) hd
  change multisetCost (D.arcCost G) B.arcs + multisetCost (D.arcCost G) F ≤
    ρ * D.regionVolume G W.1
  nlinarith

/-- Transfer the actual strongly laminar tour through the existing explicit
reduction, retaining the original instance's subtour LP value. -/
theorem regional_augmentation_original_tour {κ ρ : ℝ}
    (bound : RegionalAugmentationBound κ ρ) (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ)
    {V A : Type} [Fintype V] [Fintype A] [Nonempty V]
    (G : Network V A) (c : A → ℝ) (reduction : G.StronglyLaminarReduction c) :
    ∃ F : A → ℕ, G.Tour F ∧ multisetCost c F ≤ ρ * G.subtourValue c := by
  obtain ⟨E, finite, K, D, _, transfer⟩ := reduction
  letI : Fintype E := finite
  exact transfer ρ (regional_augmentation_tour bound hκ hρ K D)

end
end ATSP.Network
