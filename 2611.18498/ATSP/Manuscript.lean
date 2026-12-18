import ATSP.RegionLift
import ATSP.MetricShortcut

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)
variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)

variable (transportLP : TransportationLP) (coverLP : CoverLinearProgramming) (maxflow : CoverMaxFlow)
variable (rounding : BoundedCirculationRounding) (witness : LaminarWitnessExistence)

include transportLP coverLP maxflow rounding witness in
private theorem lift_positive_with_returns {J : Type} [Fintype J]
    (p : Parameters) (hp : p.Valid) (hθ : p.θ = 3 / 4)
    (γ ε : ℝ) (hγ : 1 < γ) (hε : 0 < ε) (hε' : ε < 1)
    (hthreshold : 1 / ((γ - 1) * p.θ) ≤ 1) (hα : p.α = mergingCoefficient γ ε p.θ)
    (W : G.LaminarRegion D) (B : G.Backbone) (hvol : 0 < D.regionVolume G W.1)
    (r : {v // v ∈ W.1}) (hr : r.1 ∈ B.vertices) (returns : G.RegionReturns D P W J) :
    Nonempty (G.LiftedStep (P.regionData G D) (D.arcCost G) p W B) := by
  let T := P.childTransports G D W.1 B transportLP
  obtain ⟨data, hx, hobj, -, ⟨rank, hrank, hcuts⟩, ⟨out⟩⟩ :=
    P.merge_region G D W.1 B coverLP maxflow rounding witness p hp hθ γ ε hγ hε hε'
      hthreshold hα W.2 hvol r hr returns T
  obtain ⟨M⟩ := G.restored_region_lists D P W.1 B returns.entry returns.exit W.2 r hr T p.θ
    data _ _ out _ _ rank hx hobj hrank
  exact G.lifted_region_from_merge D P W.1 B returns.entry returns.exit W.2 r hr M hp hcuts

include transportLP coverLP maxflow rounding witness in
/-- The manuscript's region split. A zero-volume region is completed
with zero-cost walks. Positive-volume regions use the cover and merge,
with the rational return labels only for a proper region. -/
theorem LaminarPaths.certified_lift
    (p : Parameters) (hp : p.Valid) (hθ : p.θ = 3 / 4)
    (γ ε : ℝ) (hγ : 1 < γ) (hε : 0 < ε) (hε' : ε < 1)
    (hthreshold : 1 / ((γ - 1) * p.θ) ≤ 1) (hα : p.α = mergingCoefficient γ ε p.θ) :
    G.CertifiedLift (P.regionData G D) (D.arcCost G) p := by
  intro W B hmeet
  rcases (D.volume_nonneg G W.1).eq_or_lt with hzero | hpos
  · exact P.zero_volume_lift G D p W B hzero.symm hmeet
  · obtain ⟨v, hv, hvB⟩ := hmeet
    let r : {v // v ∈ W.1} := ⟨v, hv⟩
    rcases W.2 with hW | hW
    · obtain ⟨T⟩ := P.proper_transport G D transportLP W.1 hW
      exact G.lift_positive_with_returns D P transportLP coverLP maxflow rounding witness p hp hθ
        γ ε hγ hε hε' hthreshold hα W B hpos r hvB (ProperTransport.returns G D P W.1 hW T)
    · exact G.lift_positive_with_returns D P transportLP coverLP maxflow rounding witness p hp hθ
        γ ε hγ hε hε' hthreshold hα W B hpos r hvB (P.top_returns G D W.1 hW)

include transportLP coverLP maxflow rounding witness in
theorem LaminarPaths.augmentation
    (p : Parameters) (hp : p.Valid) (hθ : p.θ = 3 / 4)
    (γ ε : ℝ) (hγ : 1 < γ) (hε : 0 < ε) (hε' : ε < 1)
    (hthreshold : 1 / ((γ - 1) * p.θ) ≤ 1) (hα : p.α = mergingCoefficient γ ε p.θ)
    (W : G.LaminarRegion D) (B : G.Backbone) (hmeet : ((↑W.1 : Set V) ∩ B.vertices).Nonempty) :
    ∃ F, G.Augments (↑W.1 : Set V) B F ∧ multisetCost (D.arcCost G) F ≤
      augmentationBudget p (D.regionVolume G W.1) (P.regionExterior G D W) (D.regionCoverage G W.1 B) :=
  G.recursive_augmentation (P.regionData G D) (D.arcCost G) p hp
    (P.certified_lift G D transportLP coverLP maxflow rounding witness p hp hθ γ ε hγ hε hε' hthreshold hα)
    W B hmeet

include transportLP coverLP maxflow rounding witness in
theorem LaminarPaths.lift_procedure :
    G.LiftProcedure (P.regionData G D) (D.arcCost G) := by
  intro q γ ε p hγ hε hε' hthreshold hp
  exact P.certified_lift G D transportLP coverLP maxflow rounding witness p hp rfl
    γ ε hγ hε hε' hthreshold rfl

private theorem top_volume (T : G.TopRegion (P.regionData G D) (D.arcCost G)) :
    (P.regionData G D).volume T.top = D.regionVolume G Finset.univ := by
  have h : (↑T.top.1 : Set V) = Set.univ := T.all_vertices
  have h' : T.top.1 = Finset.univ := Finset.coe_injective (h.trans Finset.coe_univ.symm)
  change D.regionVolume G T.top.1 = _
  rw [h']

include P transportLP coverLP maxflow rounding witness in
theorem LaminarPaths.strongly_laminar_12261 [Nonempty V] :
    ∃ F, G.Tour F ∧ multisetCost (D.arcCost G) F ≤ (12261 / 1000) * D.regionVolume G Finset.univ := by
  obtain ⟨T⟩ := P.top_region G D
  have hg : 1 < (explicitGamma : ℝ) := by norm_num [explicitGamma]
  have he : 0 < (explicitEpsilon : ℝ) := by norm_num [explicitEpsilon]
  have he' : (explicitEpsilon : ℝ) < 1 := by norm_num [explicitEpsilon]
  have hr : (1 : ℝ) / (((explicitGamma : ℝ) - 1) * (3 / 4)) ≤ 1 := by
    rw [explicit_threshold]
    norm_num
  obtain ⟨F, hF, hc⟩ := T.approximation_12261
    (P.lift_procedure G D transportLP coverLP maxflow rounding witness
      explicitQ explicitGamma explicitEpsilon hg he he' hr explicit_valid)
  exact ⟨F, hF, (G.top_volume D P T) ▸ hc⟩

include P transportLP coverLP maxflow rounding witness in
theorem LaminarPaths.strongly_laminar_near_limit [Nonempty V] {η : ℝ} (hη : 0 < η) :
    ∃ F, G.Tour F ∧ multisetCost (D.arcCost G) F ≤ (limitingRatio + η) * D.regionVolume G Finset.univ := by
  obtain ⟨T⟩ := P.top_region G D
  obtain ⟨F, hF, hc⟩ := T.approximation_near_limit
    (P.lift_procedure G D transportLP coverLP maxflow rounding witness) hη
  exact ⟨F, hF, (G.top_volume D P T) ▸ hc⟩

/-- The imported canonical-path theorem, in existence form. -/
def LaminarPathExistence : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (G : Network V A) (D : G.StronglyLaminar),
    Nonempty (G.LaminarPaths D.family)

variable {A' : Type} [Fintype A'] (G' : Network V A') (c' : A' → ℝ)

/-- The imported strongly laminar reduction for a fixed original
instance. It gives the LP volume and transfers the achieved cost bound
from the support graph to the original graph. -/
def StronglyLaminarReduction : Prop :=
  ∃ (E : Type) (finite : Fintype E), letI := finite
    ∃ (K : Network V E) (I : K.StronglyLaminar),
      G'.subtourValue c' = I.regionVolume K Finset.univ ∧
      ∀ ρ : ℝ, (∃ F, K.Tour F ∧ multisetCost (I.arcCost K) F ≤ ρ * I.regionVolume K Finset.univ) →
        ∃ F, G'.Tour F ∧ multisetCost c' F ≤ ρ * G'.subtourValue c'

include transportLP coverLP maxflow rounding witness in
/-- The connected spanning Eulerian output at the explicit factor. -/
theorem manuscript_approximation_12261 [Nonempty V]
    (paths : LaminarPathExistence) (reduction : G'.StronglyLaminarReduction c') :
    ∃ F, G'.Tour F ∧ multisetCost c' F ≤ (12261 / 1000) * G'.subtourValue c' := by
  obtain ⟨E, finite, K, I, -, transfer⟩ := reduction
  letI : Fintype E := finite
  obtain ⟨pathsK⟩ := paths K I
  exact transfer _ (pathsK.strongly_laminar_12261 K I transportLP coverLP maxflow rounding witness)

include transportLP coverLP maxflow rounding witness in
/-- The spanning Eulerian output for any positive additive slack. -/
theorem manuscript_approximation_near_limit [Nonempty V]
    (paths : LaminarPathExistence) (reduction : G'.StronglyLaminarReduction c') {η : ℝ} (hη : 0 < η) :
    ∃ F, G'.Tour F ∧ multisetCost c' F ≤ (limitingRatio + η) * G'.subtourValue c' := by
  obtain ⟨E, finite, K, I, -, transfer⟩ := reduction
  letI : Fintype E := finite
  obtain ⟨pathsK⟩ := paths K I
  exact transfer _ (pathsK.strongly_laminar_near_limit K I transportLP coverLP maxflow rounding witness hη)

include transportLP coverLP maxflow rounding witness in
/-- The limiting integrality ratio of the subtour relaxation. -/
theorem manuscript_integrality_ratio [Nonempty V]
    (paths : LaminarPathExistence) (reduction : G'.StronglyLaminarReduction c')
    (hc : ∀ a, 0 ≤ c' a) :
    G'.tourValue c' ≤ limitingRatio * G'.subtourValue c' := by
  obtain ⟨E, finite, K, I, hLP, transfer⟩ := reduction
  letI : Fintype E := finite
  obtain ⟨pathsK⟩ := paths K I
  obtain ⟨T⟩ := pathsK.top_region K I
  have he := K.top_volume I pathsK T
  have red : Reduction G' c' T :=
    ⟨hLP.trans he.symm, fun ρ h => transfer ρ (he ▸ h)⟩
  exact integrality_ratio red (pathsK.lift_procedure K I transportLP coverLP maxflow rounding witness) hc

include transportLP coverLP maxflow rounding witness in
/-- The explicit Hamiltonian-cycle guarantee for a directed metric. -/
theorem manuscript_metric_12261 [Nonempty V] (d : V → V → ℝ)
    (hdiag : ∀ v, d v v = 0) (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (paths : LaminarPathExistence)
    (reduction : (⟨Prod.fst, Prod.snd⟩ : Network V (V × V)).StronglyLaminarReduction
      (fun a => d a.1 a.2)) :
    ∃ (r : V) (visits : List V), visits.Nodup ∧ r ∉ visits ∧
      (∀ v, v = r ∨ v ∈ visits) ∧
      metricRouteCost d r visits r ≤
        (12261 / 1000) * (⟨Prod.fst, Prod.snd⟩ : Network V (V × V)).subtourValue (fun a => d a.1 a.2) := by
  let K : Network V (V × V) := ⟨Prod.fst, Prod.snd⟩
  obtain ⟨F, hF, hc⟩ := manuscript_approximation_12261
    (G' := K) (c' := fun a => d a.1 a.2) (transportLP := transportLP)
    (coverLP := coverLP) (maxflow := maxflow) (rounding := rounding) (witness := witness) paths reduction
  obtain ⟨r, visits, hn, hr, hs, hcost⟩ := Tour.metric_shortcut K hF d hdiag htri
  exact ⟨r, visits, hn, hr, hs, hcost.trans hc⟩

end
end ATSP.Network
