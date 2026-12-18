import ATSP.Restoration
import ATSP.Laminar

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A I : Type*} [Fintype A]

noncomputable section

/-- Weight of the laminar sets met by a set of vertices. The family
contains exactly the proper descendants of the region being priced. -/
def coveredWeight (family : Finset (Set V)) (weight : Set V → ℝ) (vertices : Set V) : ℝ :=
  ∑ L ∈ family.filter (fun L => (L ∩ vertices).Nonempty), weight L

theorem coveredWeight_mono (family : Finset (Set V)) (weight : Set V → ℝ)
    (hweight : ∀ L ∈ family, 0 ≤ weight L) {U W : Set V} (h : U ⊆ W) :
    coveredWeight family weight U ≤ coveredWeight family weight W := by
  unfold coveredWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro L hL
    obtain ⟨hLf, v, hv, hmem⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_filter.mpr ⟨hLf, v, hv, h hmem⟩
  · intro L hL _
    exact hweight L (Finset.mem_filter.mp hL).1

/-- Pick a retained path with largest covered weight. Its actual
component bounds every charged path through this child. -/
theorem select_passage_component (G : Network V A) {F : A → ℕ} (hF : G.Balanced F)
    (family : Finset (Set V)) (weight : Set V → ℝ) (hweight : ∀ L ∈ family, 0 ≤ weight L)
    (visits : Finset I) (hne : visits.Nonempty)
    (entry exit : I → V) (P : ∀ i, G.Walk (entry i) (exit i)) (W : Set V)
    (hentry : ∀ i ∈ visits, entry i ∈ W)
    (hkeep : ∀ i ∈ visits, ∀ a, (P i).counts a ≤ F a) :
    ∃ B : G.Backbone, (W ∩ B.vertices).Nonempty ∧ (∀ a, B.arcs a ≤ F a) ∧
      ∀ i ∈ visits, coveredWeight family weight (P i).vertices ≤ coveredWeight family weight B.vertices := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image visits
    (fun i => coveredWeight family weight (P i).vertices) hne
  let B := G.componentBackbone hF (entry j)
  refine ⟨B, ⟨entry j, hentry j hj, Or.inl rfl⟩, G.componentArcs_le F (entry j), ?_⟩
  intro i hi
  exact (hmax i hi).trans (coveredWeight_mono family weight hweight
    ((P j).subset_component hF (hkeep j hj)))

/-- A seed is either supported on the retained multigraph, or paid for
by additional balanced arcs inside the child. -/
structure ChildSeed (G : Network V A) (W : Set V) (retained : A → ℕ) where
  seed : G.Backbone
  paid : A → ℕ
  meets : (W ∩ seed.vertices).Nonempty
  balanced : G.Balanced paid
  inside : G.inside paid W
  contained : ∀ a, seed.arcs a ≤ (retained + paid) a

def ChildSeed.score {G : Network V A} {W : Set V} {retained : A → ℕ}
    (C : G.ChildSeed W retained) (c : A → ℝ) (q : ℝ) (coverage : G.Backbone → ℝ) : ℝ :=
  multisetCost c C.paid - q * coverage C.seed

/-- Select the best certified score, retaining the actual seed and all
arcs paid for it. This witnesses the minimum in the three choices. -/
theorem ChildSeed.choose_three {G : Network V A} {W : Set V} {retained : A → ℕ}
    (reuse diameter transport : G.ChildSeed W retained)
    (c : A → ℝ) (q : ℝ) (coverage : G.Backbone → ℝ) {a b d : ℝ}
    (hr : reuse.score c q coverage ≤ a) (hm : diameter.score c q coverage ≤ b)
    (ht : transport.score c q coverage ≤ d) :
    ∃ best : G.ChildSeed W retained, best.score c q coverage ≤ min a (min b d) := by
  rcases le_total b d with hbd | hdb
  · rw [min_eq_left hbd]
    rcases le_total a b with hab | hba
    · exact ⟨reuse, hr.trans (by rw [min_eq_left hab])⟩
    · exact ⟨diameter, hm.trans (by rw [min_eq_right hba])⟩
  · rw [min_eq_right hdb]
    rcases le_total a d with had | hda
    · exact ⟨reuse, hr.trans (by rw [min_eq_left had])⟩
    · exact ⟨transport, ht.trans (by rw [min_eq_right hda])⟩

end
end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A I Q E : Type*} [Fintype A]

/-- Assemble a recursive step from the routed outputs. Seed arcs paid
for here enter the base once, and actual connectivity is derived after
all child augmentations are added. -/
theorem lifted_step_of_routed_outputs (G : Network V A) (R : G.Regions I) (c : A → ℝ)
    (p : Parameters) (w : I) (B : G.Backbone) (s : Finset I)
    (small : ∀ i ∈ s, R.depthMeasure i < R.depthMeasure w)
    (sub : ∀ i ∈ s, R.verts i ⊆ R.verts w)
    (prices : I → ChildPrices) (localArcs terminalArcs : A → ℕ)
    (hLocal : G.Balanced localArcs ∧ G.inside localArcs (R.verts w))
    (hTerminal : G.Balanced terminalArcs ∧ G.inside terminalArcs (R.verts w))
    (seed : I → G.Backbone) (paid : I → A → ℕ)
    (seedMeets : ∀ i ∈ s, (R.verts i ∩ (seed i).vertices).Nonempty)
    (paidInside : ∀ i ∈ s, G.Balanced (paid i) ∧ G.inside (paid i) (R.verts i))
    (seedSupport : ∀ i ∈ s, ∀ a, (seed i).arcs a ≤ (B.arcs + (localArcs + terminalArcs + paid i)) a)
    (seedScore : ∀ i ∈ s, multisetCost c (paid i) - p.q * R.coverage i (seed i) ≤
      (prices i).seedScore p)
    (partition : R.volume w = R.coverage w B + ∑ i ∈ s, ((prices i).boundary + (prices i).volume))
    (volume : ∀ i ∈ s, (prices i).volume = R.volume i)
    (exterior : ∀ i ∈ s, (prices i).exterior = R.exterior i)
    (K : Network Q E) (H : E → ℕ) (π : V → Q)
    (fiber : ∀ u v, π u = π v →
      u = v ∨ (u ∈ B.vertices ∧ v ∈ B.vertices) ∨
        ∃ i ∈ s, u ∈ R.verts i ∧ v ∈ R.verts i)
    (realize : ∀ e, 0 < H e →
      ∃ u v, π u = K.tail e ∧ π v = K.head e ∧
        G.weakReach (B.arcs + (localArcs + terminalArcs)) u v)
    (quotientSpans : ∀ v ∈ R.verts w, K.weakReach H (π B.root) (π v))
    {quotientCost : ℝ} (corrections : I → ℝ)
    (hLocalCost : multisetCost c localArcs ≤ ∑ i ∈ s, p.α * ((prices i).boundary +
      (prices i).diameter * max p.θ (min (prices i).t 1)))
    (hQuotientCost : quotientCost ≤ 2 * (R.exterior w + R.coverage w B +
      ∑ i ∈ s, ((prices i).boundary + (prices i).diameter *
        (p.inflation (prices i).f (prices i).z (prices i).u - p.lambda * (prices i).f))))
    (hTerminalCost : multisetCost c terminalArcs ≤ quotientCost + ∑ i ∈ s, corrections i)
    (hCorrection : ∀ i ∈ s, corrections i ≤ (prices i).diameter *
      (4 * max ((1 + p.lambda) * min (prices i).t 1 -
        p.inflation (prices i).f (prices i).z (prices i).u) 0)) :
    Nonempty (G.LiftedStep R c p w B) := by
  let base := localArcs + terminalArcs + ∑ i ∈ s, paid i
  have hInsidePaid : G.inside (∑ i ∈ s, paid i) (R.verts w) :=
    G.inside_sum s paid _ fun i hi a ha =>
      let h := (paidInside i hi).2 a ha
      ⟨sub i hi h.1, sub i hi h.2⟩
  refine ⟨{
    children := s
    seed := seed
    prices := prices
    seedCost := fun i => multisetCost c (paid i)
    base := base
    smaller := small
    meets := seedMeets
    subset := sub
    base_balanced := G.balanced_add (G.balanced_add hLocal.1 hTerminal.1)
      (G.balanced_sum s paid fun i hi => (paidInside i hi).1)
    base_inside := ?_
    attach := ?_
    partition := partition
    child_volume := volume
    child_exterior := exterior
    seed_score := seedScore
    base_cost := ?_
  }⟩
  · intro a ha
    change 0 < localArcs a + terminalArcs a + (∑ i ∈ s, paid i) a at ha
    by_cases hl : 0 < localArcs a
    · exact hLocal.2 a hl
    by_cases ht : 0 < terminalArcs a
    · exact hTerminal.2 a ht
    exact hInsidePaid a (by omega)
  · intro F hF
    apply G.restoration_attaches K B base H π s R.verts seed F _ hF fiber _ quotientSpans
    · intro i hi a
      have hp := sum_arcs_le (F := paid) hi a
      have hs := seedSupport i hi a
      change (seed i).arcs a ≤ B.arcs a + (localArcs a + terminalArcs a + (∑ j ∈ s, paid j) a)
      change (seed i).arcs a ≤ B.arcs a + (localArcs a + terminalArcs a + paid i a) at hs
      omega
    · intro e he
      obtain ⟨u, v, hu, hv, hr⟩ := realize e he
      refine ⟨u, v, hu, hv, G.weakReach_mono (fun a => ?_) hr⟩
      change B.arcs a + (localArcs a + terminalArcs a) ≤
        B.arcs a + (localArcs a + terminalArcs a + (∑ j ∈ s, paid j) a)
      omega
  · apply ATSP.lifted_base_cost s prices p hLocalCost hQuotientCost hTerminalCost hCorrection
    dsimp [base]
    rw [multisetCost_add, multisetCost_add, multisetCost_sum]

end ATSP.Network
