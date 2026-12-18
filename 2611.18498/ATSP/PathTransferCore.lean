import ATSP.PathCompletion
import ATSP.PathEnvelope

/-! Assemble regional augmentations on an actual initial walk, then compare
the two completed walks. The initial-walk hypotheses are discharged by the
constructions and dual accounting in the companion files. -/

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I]
variable (G : Network V A)

/-- Sum the regional cost guarantees and open the augmented backbone into
an actual spanning walk, preserving the original objective by potentials. -/
theorem Walk.complete_with_regional_cost {s t : V} (P : G.Walk s t)
    (W : I → Set V) (m d cov : I → ℝ) (κ ρ : ℝ)
    (c cy : A → ℝ) (π : V → ℝ)
    (hcy : ∀ a, cy a = c a + π (G.tail a) - π (G.head a))
    (hcover : ∀ v, ∃ i, v ∈ W i)
    (augment : ∀ i, ∃ F : A ⊕ Bool → ℕ,
      (G.pathExtension s t).Augments (some '' W i) P.extensionBackbone F ∧
      multisetCost (Sum.elim cy (fun _ => 0)) F ≤ ρ * m i + κ * d i - (ρ - κ) * cov i) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ multisetCost cy P.counts + ρ * (∑ i, m i) +
        κ * (∑ i, d i) - (ρ - κ) * (∑ i, cov i) - π s + π t := by
  choose F hF hprice using augment
  obtain ⟨Q, hspan, heq⟩ := G.complete_path_cost_potential P Finset.univ W F c cy π hcy
    (fun i _ => hF i) (fun v => Or.inr (by
      obtain ⟨i, hi⟩ := hcover v
      exact ⟨i, Finset.mem_univ _, hi⟩))
  refine ⟨Q, hspan, ?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hprice i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [heq]
  linarith

/-- Complete and compare the two constructed initial walks. This is the
shared graph-to-scalar step of the transfer, before specializing the walks
or proving that an augmentation theorem supplies the regional guarantees. -/
theorem complete_two_initial_walks {s t : V}
    (W : I → Set V) (m d : I → ℝ) (cov : I → Set V → ℝ)
    (c cy : A → ℝ) (π : V → ℝ) (κ ρ τ M D LP : ℝ)
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hD0 : 0 ≤ D) (hDM : D ≤ M)
    (hMLP : M ≤ 2 * LP / (2 - τ))
    (hm : ∑ i, m i = M) (hd : ∑ i, d i = D)
    (hlp : LP = M - π s + π t)
    (hcy : ∀ a, cy a = c a + π (G.tail a) - π (G.head a))
    (hcover : ∀ v, ∃ i, v ∈ W i)
    (augment : ∀ (P : G.Walk s t) i, ∃ F : A ⊕ Bool → ℕ,
      (G.pathExtension s t).Augments (some '' W i) P.extensionBackbone F ∧
      multisetCost (Sum.elim cy (fun _ => 0)) F ≤
        ρ * m i + κ * d i - (ρ - κ) * cov i P.vertices)
    (keep most : G.Walk s t)
    (hkeep_cost : multisetCost cy keep.counts ≤ τ * M + D)
    (hkeep_cov : τ * M ≤ ∑ i, cov i keep.vertices)
    (hmost_cost : multisetCost cy most.counts ≤ 3 * D)
    (hmost_cov : D ≤ ∑ i, cov i most.vertices) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ pathTransferFactor κ ρ * LP := by
  obtain ⟨Q₁, hspan₁, hcost₁⟩ := keep.complete_with_regional_cost G W m d
    (fun i => cov i keep.vertices) κ ρ c cy π hcy hcover (augment keep)
  obtain ⟨Q₂, hspan₂, hcost₂⟩ := most.complete_with_regional_cost G W m d
    (fun i => cov i most.vertices) κ ρ c cy π hcy hcover (augment most)
  rw [hm, hd] at hcost₁ hcost₂
  have hρκ : 0 ≤ ρ - κ := by linarith
  have h₁ : multisetCost c Q₁.counts ≤
      LP + (ρ - 1 - (ρ - κ - 1) * τ) * M + (κ + 1) * D := by
    have hcredit := mul_le_mul_of_nonneg_left hkeep_cov hρκ
    nlinarith
  have h₂ : multisetCost c Q₂.counts ≤
      LP + (ρ - 1) * M - (ρ - 2 * κ - 3) * D := by
    have hcredit := mul_le_mul_of_nonneg_left hmost_cov hρκ
    nlinarith
  have hmin := twoWalk_completion_bound hκ hρ hτ0 hτ1 hD0 hDM hMLP
    ((min_le_left (multisetCost c Q₁.counts) (multisetCost c Q₂.counts)).trans h₁)
    ((min_le_right (multisetCost c Q₁.counts) (multisetCost c Q₂.counts)).trans h₂)
  by_cases hle : multisetCost c Q₁.counts ≤ multisetCost c Q₂.counts
  · exact ⟨Q₁, hspan₁, by simpa [min_eq_left hle] using hmin⟩
  · exact ⟨Q₂, hspan₂, by simpa [min_eq_right (le_of_not_ge hle)] using hmin⟩

end ATSP.Network
