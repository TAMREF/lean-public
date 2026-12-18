import ATSP.PathRouteExtraction
import ATSP.PathTransferCore
import ATSP.PathSupport
import ATSP.VertebrateTransfer

/-! The path transfer on the positive optimal support, followed by the
explicit support embedding into the original instance. -/

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] {G : Network V A}
variable {c : A → ℝ} {s t : V} (N : G.PathNormalizedData c s t)

omit [Fintype V] in
/-- Normalize the actual two-path price by dual mass. Totalized division
covers zero mass; the bounds force the two-path price to vanish then. -/
theorem PathNormalizedData.two_cost_fraction :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧
      multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts = τ * N.mass ∧
      N.mass ≤ 2 * G.pathLPValue c s t / (2 - τ) := by
  let a := multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts
  have ha0 : 0 ≤ a := N.two_cost_bounds.1
  have ham : a ≤ N.mass := N.two_cost_bounds.2
  have hm : 0 ≤ N.mass := ha0.trans ham
  let τ := a / N.mass
  have ht0 : 0 ≤ τ := div_nonneg ha0 hm
  have ht1 : τ ≤ 1 := by
    by_cases hz : N.mass = 0
    · simp [τ, hz]
    · exact (div_le_one (lt_of_le_of_ne hm (Ne.symm hz))).mpr ham
  have heq : a = τ * N.mass := by
    by_cases hz : N.mass = 0
    · have ha : a = 0 := by linarith
      simp [ha, hz]
    · dsimp [τ]
      exact (div_mul_cancel₀ a hz).symm
  refine ⟨τ, ht0, ht1, heq, ?_⟩
  apply (le_div_iff₀ (by linarith : 0 < 2 - τ)).mpr
  have h := N.mass_lp_inequality
  change 2 * N.mass ≤ 2 * G.pathLPValue c s t + a at h
  rw [heq] at h
  nlinarith

include N in
/-- The complete new two-walk transfer on the positive optimal support.
The one selected canonical-path family supplies both initial walks and every
regional call; no initial-walk or output bound is an external premise. -/
theorem PathNormalizedData.path_transfer {κ ρ : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) (regional : RegionalAugmentationBound κ ρ) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ pathTransferFactor κ ρ * G.pathLPValue c s t := by
  obtain ⟨P, hP⟩ := regional (G.pathExtension s t) (N.extension N.positive_cut_contained)
  obtain ⟨R, hR⟩ := N.component_routes_from_fixed_paths P
  obtain ⟨keep, hretain, hkeep, hkeepcov⟩ := R.keep_walk
  obtain ⟨most, hmost, hmostcov⟩ := R.most_walk
  obtain ⟨τ, ht0, ht1, hprice, hmass⟩ := N.two_cost_fraction
  have augment : ∀ (Q : G.Walk s t) (i : Fin N.components.count),
      ∃ F : A ⊕ Bool → ℕ,
        (G.pathExtension s t).Augments (some '' (↑(N.components.part i) : Set V)) Q.extensionBackbone F ∧
        multisetCost (Sum.elim N.arcCost (fun _ => 0)) F ≤
          ρ * N.componentMass i + κ * R.diameter i - (ρ - κ) * N.componentCoverage i Q.vertices := by
    intro Q i
    have hmeet : ((↑(N.componentRegion i).1 : Set (Option V)) ∩ Q.extensionBackbone.vertices).Nonempty := by
      obtain ⟨v, hv, hi⟩ := N.components.walk_visits Q i
      refine ⟨some v, ?_, ?_⟩
      · change some v ∈ pathLift (N.components.part i)
        simp [hi]
      · rw [Walk.extensionBackbone_vertices]
        exact Or.inr ⟨v, hv, rfl⟩
    obtain ⟨F, hF, hc⟩ := hP (N.componentRegion i) Q.extensionBackbone hmeet
      (R.diameter i) (R.diameter_bounds i).1 (hR i)
    have hin : (G.pathExtension s t).inside F (some '' (↑(N.components.part i) : Set V)) := by
      simpa only [PathNormalizedData.componentRegion, coe_pathLift] using hF.2.1
    dsimp only [PathNormalizedData.componentRegion] at hc
    rw [N.extension_internal_multisetCost N.positive_cut_contained i F hin,
      N.extension_volume, N.extension_coverage] at hc
    refine ⟨F, ?_, hc⟩
    simpa only [PathNormalizedData.componentRegion, coe_pathLift] using hF
  apply G.complete_two_initial_walks (fun i => (↑(N.components.part i) : Set V))
    N.componentMass R.diameter N.componentCoverage c N.arcCost N.potential
    κ ρ τ N.mass (∑ i, R.diameter i) (G.pathLPValue c s t)
    hκ hρ ht0 ht1 R.sum_diameter_bounds.1 R.sum_diameter_bounds.2 hmass
    N.component_mass_sum rfl N.lp_eq N.support_cost
    (fun v => ⟨N.components.rank v, by simp⟩) augment keep most
  · rwa [hprice] at hkeep
  · rwa [hprice] at hkeepcov
  · exact hmost
  · exact hmostcov

/-- Lemma 7.2's path implication on the original graph. The only path-side
external input is the faithfully stated standard LP/support normalization. -/
theorem path_transfer (normalization : PathNormalizationExistence)
    {κ ρ : ℝ} (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ)
    (regional : RegionalAugmentationBound κ ρ)
    (G : Network V A) (c : A → ℝ) (s t : V) (hst : s ≠ t)
    (hc : ∀ a, 0 ≤ c a) (hfeas : ∃ x, G.PathFeasible s t x) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ pathTransferFactor κ ρ * G.pathLPValue c s t := by
  obtain ⟨E, finite, H, d, ⟨N⟩, ⟨J⟩⟩ := normalization G c s t hst hc hfeas
  letI : Fintype E := finite
  exact J.transfer (N.path_transfer hκ hρ regional)

end
end ATSP.Network
