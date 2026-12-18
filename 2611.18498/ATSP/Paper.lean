import ATSP.Manuscript

/-! Interfaces for the current tour-and-path paper. The existing graph,
flow, cover, and recursive proofs are reused. These are existence/cost
statements conditional on the explicitly supplied external results; they
do not assert polynomial running time or the path-transfer theorem. -/

open scoped BigOperators
open Classical

namespace ATSP

/-- The paper's target ratio is `ρ`; the legacy implementation stores `ρ - 2`. -/
theorem paper_parameters_valid {ρ α θ : ℝ}
    (hρ : 10 ≤ ρ) (hα : 0 ≤ α) (hθ : 0 ≤ θ)
    (hθupper : θ ≤ 1 - 2 / (ρ - 2))
    (hcost : α + 6 + 4 / (ρ - 3) ≤ ρ) :
    (⟨ρ - 2, α, θ⟩ : Parameters).Valid := by
  have hden : 0 < ρ - 3 := by linarith
  have heq : ρ - 2 - 1 = ρ - 3 := by ring
  constructor
  · change 1 < ρ - 2
    linarith
  · exact hα
  · exact hθ
  · exact hθupper
  · change 1 / (ρ - 2 - 1) ≤ 1
    rw [heq, div_le_iff₀ hden]
    linarith
  · change 0 ≤ ρ - 2 - α - 4 * (1 + 1 / (ρ - 2 - 1))
    rw [heq]
    have hdiv : 4 / (ρ - 3) = 4 * (1 / (ρ - 3)) := by ring
    rw [hdiv] at hcost
    linarith

/-- The same recursive cost expression, in the notation of Theorem 6.4. -/
theorem augmentationBudget_paper (ρ α θ M e coverage : ℝ) :
    augmentationBudget ⟨ρ - 2, α, θ⟩ M e coverage =
      ρ * M + 2 * e - (ρ - 2) * coverage := by
  unfold augmentationBudget
  ring

namespace Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

omit [Fintype V] in
/-- The existing `Augments` predicate is exactly internal balance and
connectivity on the inherited backbone together with the target region. -/
theorem augments_iff_connected_union (W : Set V) (B : G.Backbone) (F : A → ℕ) :
    G.Augments W B F ↔ G.Balanced F ∧ G.inside F W ∧
      ∀ u ∈ B.vertices ∪ W, ∀ v ∈ B.vertices ∪ W,
        G.weakReach (B.arcs + F) u v := by
  constructor
  · rintro ⟨hb, hi, hs⟩
    have hr (v : V) (hv : v ∈ B.vertices ∪ W) :
        G.weakReach (B.arcs + F) B.root v := by
      rcases hv with hv | hv
      · rcases hv with rfl | hv
        · exact .refl
        · exact G.weakReach_mono (fun a => Nat.le_add_right ..) (B.connected v hv)
      · exact hs v hv
    exact ⟨hb, hi, fun u hu v hv => (G.weakReach_symm (hr u hu)).trans (hr v hv)⟩
  · rintro ⟨hb, hi, hc⟩
    exact ⟨hb, hi, fun v hv => hc B.root (Or.inl (Or.inl rfl)) v (Or.inr hv)⟩

noncomputable section

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)

/-- Boundary closure satisfies `e_W ≤ d_W`. The statement accepts any
nonnegative upper bound on the fixed nice paths, hence their maximum. -/
theorem LaminarPaths.regionExterior_le (lp : TransportationLP)
    (W : G.LaminarRegion D) {d : ℝ} (hd : 0 ≤ d)
    (hpaths : ∀ u v, P.augmentedCost G D W u v ≤ d) :
    P.regionExterior G D W ≤ d := by
  rcases W with ⟨W, hW | hW⟩
  · obtain ⟨T⟩ := P.proper_transport G D lp W hW
    rw [T.regionExterior_eq]
    have hmass : ∑ v : ↥(W : Set V), (D.exitMass G W v : ℝ) = 1 := by
      have h := congrArg (Rat.castHom ℝ) (D.exitMass_total G W hW)
      rw [map_sum, map_one] at h
      exact h
    have hb := T.reverse.transport_range (d := d)
      (C := fun u v => multisetCost (D.arcCost G) (P.path ⟨W, Or.inl hW⟩ u v).counts)
      (a := fun u => D.endpointWeight G W u.1)
      (b := fun v => D.endpointWeight G W v.1) hmass (fun u v => by
        have h := hpaths u v
        unfold LaminarPaths.augmentedCost at h
        linarith)
    have hb' : T.R + T.μ ≤ d := by
      simpa only [ProperTransport.R, ProperTransport.μ, endpointValue, add_comm] using hb
    linarith [T.μ_nonneg]
  · rw [P.regionExterior_top G D _ hW]
    exact hd

variable (transportLP : TransportationLP) (coverLP : CoverLinearProgramming)
variable (maxflow : CoverMaxFlow) (rounding : BoundedCirculationRounding)
variable (witness : LaminarWitnessExistence)

include transportLP coverLP maxflow rounding witness in
/-- Theorem 6.4, existence and cost at `θ = 3/4`, the choice used by the
main result. No cover, lifting, or recursive proof is duplicated. -/
theorem LaminarPaths.paper_augmentation
    (ρ γ δ : ℝ) (hρ : 10 ≤ ρ) (hγ : 1 < γ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hthreshold : 1 / ((γ - 1) * (3 / 4)) ≤ 1)
    (hcost : mergingCoefficient γ δ (3 / 4) + 6 + 4 / (ρ - 3) ≤ ρ)
    (W : G.LaminarRegion D) (B : G.Backbone)
    (hmeet : ((↑W.1 : Set V) ∩ B.vertices).Nonempty) :
    ∃ F, G.Augments (↑W.1 : Set V) B F ∧
      multisetCost (D.arcCost G) F ≤ ρ * D.regionVolume G W.1 +
        2 * P.regionExterior G D W - (ρ - 2) * D.regionCoverage G W.1 B := by
  have hα : 0 ≤ mergingCoefficient γ δ (3 / 4) := by
    unfold mergingCoefficient
    positivity
  have hθ : (3 / 4 : ℝ) ≤ 1 - 2 / (ρ - 2) := by
    have hd : 0 < ρ - 2 := by linarith
    have hdiv : 2 / (ρ - 2) ≤ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ hd]
      linarith
    linarith
  have hp := paper_parameters_valid hρ hα (show (0 : ℝ) ≤ 3 / 4 by norm_num) hθ hcost
  obtain ⟨F, hF, hc⟩ := P.augmentation G D transportLP coverLP maxflow rounding witness
    ⟨ρ - 2, mergingCoefficient γ δ (3 / 4), 3 / 4⟩ hp rfl
    γ δ hγ hδ hδ' hthreshold rfl W B hmeet
  exact ⟨F, hF, (augmentationBudget_paper ..) ▸ hc⟩

include transportLP coverLP maxflow rounding witness in
/-- Supplies the cost/feasibility premise of Lemma 7.2 at `κ = 2`.
It does not assert the unformalized two-walk path conclusion. -/
theorem LaminarPaths.paper_transfer_input
    (ρ γ δ : ℝ) (hρ : 10 ≤ ρ) (hγ : 1 < γ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hthreshold : 1 / ((γ - 1) * (3 / 4)) ≤ 1)
    (hcost : mergingCoefficient γ δ (3 / 4) + 6 + 4 / (ρ - 3) ≤ ρ)
    (W : G.LaminarRegion D) (B : G.Backbone)
    (hmeet : ((↑W.1 : Set V) ∩ B.vertices).Nonempty)
    (d : ℝ) (hd : 0 ≤ d) (hpaths : ∀ u v, P.augmentedCost G D W u v ≤ d) :
    3 * (2 : ℝ) + 2 ≤ ρ ∧
      ∃ F, G.Augments (↑W.1 : Set V) B F ∧
        multisetCost (D.arcCost G) F ≤ ρ * D.regionVolume G W.1 +
          2 * d - (ρ - 2) * D.regionCoverage G W.1 B := by
  obtain ⟨F, hF, hc⟩ := P.paper_augmentation G D transportLP coverLP maxflow rounding witness
    ρ γ δ hρ hγ hδ hδ' hthreshold hcost W B hmeet
  have he := P.regionExterior_le G D transportLP W hd hpaths
  exact ⟨by linarith, F, hF, by linarith⟩

end
end Network
end ATSP
