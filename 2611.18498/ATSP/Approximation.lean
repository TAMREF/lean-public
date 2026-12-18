import ATSP.Augmentation
import ATSP.Parameters

namespace ATSP.Network

noncomputable section

variable {V A I : Type*} [Fintype A]

def Tour (G : Network V A) (F : A → ℕ) : Prop :=
  G.Balanced F ∧ ∃ root : V, ∀ v, G.weakReach F root v

def subtourValue (G : Network V A) (c : A → ℝ) : ℝ :=
  sInf {value | ∃ x : A → ℝ, G.SubtourFeasible x ∧ cost c x = value}

def tourValue (G : Network V A) (c : A → ℝ) : ℝ :=
  sInf {value | ∃ F : A → ℕ, G.Tour F ∧ multisetCost c F = value}

/-- Top-level data from the laminar reduction and a maximum-diameter seed. -/
structure TopRegion (G : Network V A) (R : G.Regions I) (c : A → ℝ) where
  top : I
  all_vertices : R.verts top = Set.univ
  no_exterior : R.exterior top = 0
  volume_nonneg : 0 ≤ R.volume top
  seed : G.Backbone
  diameter : ℝ
  diameter_nonneg : 0 ≤ diameter
  seed_cost : multisetCost c seed.arcs ≤ 2 * diameter
  seed_coverage : diameter ≤ R.coverage top seed

variable {G : Network V A} {R : G.Regions I} {c : A → ℝ}

theorem TopRegion.approximation (T : G.TopRegion R c) {p : Parameters} (hp : p.Valid)
    (makeStep : G.CertifiedLift R c p) :
    ∃ F, G.Tour F ∧ multisetCost c F ≤ (2 + p.q) * R.volume T.top := by
  have hmeet : ((R.verts T.top) ∩ T.seed.vertices).Nonempty :=
    ⟨T.seed.root, T.all_vertices ▸ Set.mem_univ _, Or.inl rfl⟩
  obtain ⟨F, ⟨hbalanced, -, hspan⟩, hcost⟩ := G.recursive_augmentation R c p hp makeStep
    T.top T.seed hmeet
  refine ⟨T.seed.arcs + F,
    ⟨G.balanced_add T.seed.balanced hbalanced, T.seed.root,
      fun v => hspan v (T.all_vertices ▸ Set.mem_univ _)⟩, ?_⟩
  rw [multisetCost_add]
  unfold augmentationBudget at hcost
  rw [T.no_exterior] at hcost
  have hq := hp.q_ge_two
  have hq' : 0 ≤ p.q := by linarith
  have ha := mul_le_mul_of_nonneg_left T.seed_coverage hq'
  have hd := mul_nonneg (sub_nonneg.mpr hq) T.diameter_nonneg
  linarith [T.seed_cost]

/-- The lift procedure is needed only at the rational parameters satisfying the
merging threshold and the scalar conditions. -/
def LiftProcedure (G : Network V A) (R : G.Regions I) (c : A → ℝ) : Prop :=
  ∀ (q γ ε : ℚ), let p : Parameters := ⟨q, mergingCoefficient γ ε (3 / 4), 3 / 4⟩
    1 < (γ : ℝ) → 0 < (ε : ℝ) → (ε : ℝ) < 1 →
    1 / (((γ : ℝ) - 1) * (3 / 4)) ≤ 1 → p.Valid →
    G.CertifiedLift R c p

theorem TopRegion.approximation_12261 (T : G.TopRegion R c)
    (lift : G.CertifiedLift R c explicitParameters) :
    ∃ F, G.Tour F ∧ multisetCost c F ≤ (12261 / 1000) * R.volume T.top := by
  obtain ⟨F, hF, hcost⟩ := T.approximation explicit_valid lift
  exact ⟨F, hF, explicit_ratio ▸ hcost⟩

theorem TopRegion.approximation_near_limit (T : G.TopRegion R c) (lift : G.LiftProcedure R c)
    {η : ℝ} (hη : 0 < η) :
    ∃ F, G.Tour F ∧ multisetCost c F ≤ (limitingRatio + η) * R.volume T.top := by
  obtain ⟨q, γ, ε, hγ, hε, hε', hthreshold, hp, hratio⟩ := rational_parameters_near_limit hη
  obtain ⟨F, hF, hcost⟩ := T.approximation hp (lift q γ ε hγ hε hε' hthreshold hp)
  exact ⟨F, hF, hcost.trans (mul_le_mul_of_nonneg_right hratio.le T.volume_nonneg)⟩

/-- The imported reduction is exposed as a transfer of any achieved factor,
including the equality between the top laminar volume and the original LP value. -/
structure Reduction {V' A' : Type*} [Fintype A'] (G' : Network V' A') (c' : A' → ℝ)
    (T : G.TopRegion R c) : Prop where
  lp_eq : G'.subtourValue c' = R.volume T.top
  transfer : ∀ ρ : ℝ, (∃ F, G.Tour F ∧ multisetCost c F ≤ ρ * R.volume T.top) →
    ∃ F', G'.Tour F' ∧ multisetCost c' F' ≤ ρ * G'.subtourValue c'

theorem approximation_12261 {V' A' : Type*} [Fintype A'] {G' : Network V' A'} {c' : A' → ℝ}
    {T : G.TopRegion R c} (red : Reduction G' c' T) (lift : G.CertifiedLift R c explicitParameters) :
    ∃ F, G'.Tour F ∧ multisetCost c' F ≤ (12261 / 1000) * G'.subtourValue c' :=
  red.transfer _ (T.approximation_12261 lift)

theorem approximation_near_limit {V' A' : Type*} [Fintype A'] {G' : Network V' A'} {c' : A' → ℝ}
    {T : G.TopRegion R c} (red : Reduction G' c' T) (lift : G.LiftProcedure R c)
    {η : ℝ} (hη : 0 < η) :
    ∃ F, G'.Tour F ∧ multisetCost c' F ≤ (limitingRatio + η) * G'.subtourValue c' :=
  red.transfer _ (T.approximation_near_limit lift hη)

/-- Integrality-ratio form, using the infimum of the cost of spanning tours. -/
theorem integrality_ratio {V' A' : Type*} [Fintype A'] {G' : Network V' A'} {c' : A' → ℝ}
    {T : G.TopRegion R c} (red : Reduction G' c' T) (lift : G.LiftProcedure R c)
    (hc : ∀ a, 0 ≤ c' a) :
    G'.tourValue c' ≤ limitingRatio * G'.subtourValue c' := by
  have hbdd : BddBelow {value | ∃ F, G'.Tour F ∧ multisetCost c' F = value} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨F, _, rfl⟩
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (by positivity)
  have hlp : 0 ≤ G'.subtourValue c' := red.lp_eq ▸ T.volume_nonneg
  by_contra! h
  let η := (G'.tourValue c' - limitingRatio * G'.subtourValue c') / (G'.subtourValue c' + 1)
  have hden : 0 < G'.subtourValue c' + 1 := by linarith
  have hη : 0 < η := div_pos (sub_pos.mpr h) hden
  have heq : η * (G'.subtourValue c' + 1) = G'.tourValue c' - limitingRatio * G'.subtourValue c' :=
    div_mul_cancel₀ _ hden.ne'
  obtain ⟨F, hF, hcost⟩ := approximation_near_limit red lift hη
  have hmin : G'.tourValue c' ≤ multisetCost c' F :=
    csInf_le hbdd ⟨F, hF, rfl⟩
  nlinarith

end
end ATSP.Network
