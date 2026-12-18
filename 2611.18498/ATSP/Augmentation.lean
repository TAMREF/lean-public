import ATSP.Cover
import ATSP.Merging

open scoped BigOperators

namespace ATSP

noncomputable section

/-- A missed child's boundary weight, internal volume, diameter, and normalized prices.
For a zero diameter the scaled terms vanish. -/
structure ChildPrices where
  boundary : ℝ
  volume : ℝ
  diameter : ℝ
  t : ℝ
  f : ℝ
  z : ℝ
  u : ℝ
  boundary_nonneg : 0 ≤ boundary
  diameter_nonneg : 0 ≤ diameter
  forward_nonneg : 0 ≤ f
  endpoint_nonneg : 0 ≤ u
  reverse_range : z + u ≤ 1

namespace ChildPrices

def localAndTerminal (C : ChildPrices) (p : Parameters) : ℝ :=
  let τ := p.inflation C.f C.z C.u
  let s := min C.t 1
  (2 + p.α) * C.boundary + C.diameter *
    (2 * τ + p.α * max p.θ s + 4 * max ((1 + p.lambda) * s - τ) 0 -
      2 * p.lambda * C.f)

def seedScore (C : ChildPrices) (p : Parameters) : ℝ :=
  C.diameter * min (-p.q * C.t) (min (2 - p.q) (C.f - (p.q - 1) * C.z - p.q * C.u))

def exterior (C : ChildPrices) : ℝ := C.diameter * (C.z - C.u)

/-- Equations `eq:three-choices` and `eq:scalar` imply the cost paid for one child. -/
theorem charge (C : ChildPrices) {p : Parameters} (h : p.Valid) :
    C.localAndTerminal p + C.seedScore p + 2 * C.exterior + (2 + p.q) * C.volume ≤
      (2 + p.q) * (C.boundary + C.volume) := by
  obtain ⟨hslack, hnonpos⟩ := Parameters.scalar_bound (t := C.t) h
    C.forward_nonneg C.endpoint_nonneg C.reverse_range
  have hscalar := hslack.trans hnonpos
  have hd := mul_nonpos_of_nonneg_of_nonpos C.diameter_nonneg hscalar
  have hb := mul_le_mul_of_nonneg_right h.alpha_le_q C.boundary_nonneg
  unfold localAndTerminal seedScore exterior
  unfold Parameters.childCharge at hd
  dsimp only at hd ⊢
  nlinarith

end ChildPrices

def augmentationBudget (p : Parameters) (volume exterior coverage : ℝ) : ℝ :=
  2 * exterior + 2 * volume + p.q * (volume - coverage)

/-- Paying for the uncovered partition gives the invariant at the parent. -/
theorem sum_child_charges {I : Type*} {children : Finset I} {C : I → ChildPrices}
    {p : Parameters} (h : p.Valid) {volume exterior coverage : ℝ}
    (hpartition : volume = coverage + ∑ i ∈ children, ((C i).boundary + (C i).volume)) :
    2 * exterior + 2 * coverage +
      (∑ i ∈ children, ((C i).localAndTerminal p + (C i).seedScore p +
        2 * (C i).exterior + (2 + p.q) * (C i).volume)) ≤
      augmentationBudget p volume exterior coverage := by
  have hs := Finset.sum_le_sum (s := children) fun i _ => (C i).charge h
  rw [← Finset.mul_sum] at hs
  unfold augmentationBudget
  rw [hpartition]
  linarith

namespace Network

variable {V A I : Type*} [Fintype A]

/-- The laminar region data used by the induction. A top region has exterior zero. -/
structure Regions (G : Network V A) (I : Type*) where
  verts : I → Set V
  depthMeasure : I → ℕ
  volume : I → ℝ
  exterior : I → ℝ
  coverage : I → G.Backbone → ℝ

/-- A valid augmentation stays inside the region and connects it to the inherited root. -/
def Augments (G : Network V A) (W : Set V) (B : G.Backbone) (F : A → ℕ) : Prop :=
  G.Balanced F ∧ G.inside F W ∧ ∀ v ∈ W, G.weakReach (B.arcs + F) B.root v

variable (G : Network V A) (R : G.Regions I) (c : A → ℝ) (p : Parameters)

/-- Data to be supplied by contraction, covering, merging, and lifting for one region.
The cost of any fresh child seed is charged in `base` before its recursive augmentation. -/
structure LiftedStep (w : I) (B : G.Backbone) where
  children : Finset I
  seed : I → G.Backbone
  prices : I → ChildPrices
  seedCost : I → ℝ
  base : A → ℕ
  smaller : ∀ i ∈ children, R.depthMeasure i < R.depthMeasure w
  meets : ∀ i ∈ children, ((R.verts i) ∩ (seed i).vertices).Nonempty
  subset : ∀ i ∈ children, R.verts i ⊆ R.verts w
  base_balanced : G.Balanced base
  base_inside : G.inside base (R.verts w)
  attach : ∀ F : I → A → ℕ, (∀ i ∈ children, G.Augments (R.verts i) (seed i) (F i)) →
    ∀ v ∈ R.verts w, G.weakReach (B.arcs + (base + ∑ i ∈ children, F i)) B.root v
  partition : R.volume w = R.coverage w B +
    ∑ i ∈ children, ((prices i).boundary + (prices i).volume)
  child_volume : ∀ i ∈ children, (prices i).volume = R.volume i
  child_exterior : ∀ i ∈ children, (prices i).exterior = R.exterior i
  seed_score : ∀ i ∈ children, seedCost i - p.q * R.coverage i (seed i) ≤ (prices i).seedScore p
  base_cost : multisetCost c base ≤ 2 * R.exterior w + 2 * R.coverage w B +
    ∑ i ∈ children, ((prices i).localAndTerminal p + seedCost i)

/-- For each admissible subproblem, the graph construction supplies one lifted step. -/
def CertifiedLift : Prop :=
  ∀ w B, ((R.verts w) ∩ B.vertices).Nonempty → Nonempty (G.LiftedStep R c p w B)

/-- The recursive augmentation invariant, conditional on obtaining a certified lift
at every region and seed. The well-founded measure makes this an induction over
actual subproblems even when their seeds depend on the parent backbone. -/
theorem recursive_augmentation (hp : p.Valid)
    (makeStep : G.CertifiedLift R c p)
    (w : I) (B : G.Backbone) (hB : ((R.verts w) ∩ B.vertices).Nonempty) :
    ∃ F, G.Augments (R.verts w) B F ∧
      multisetCost c F ≤ augmentationBudget p (R.volume w) (R.exterior w) (R.coverage w B) := by
  classical
  induction w using (measure R.depthMeasure).wf.induction generalizing B with
  | h w ih =>
    obtain ⟨S⟩ := makeStep w B hB
    have hex (i : I) (hi : i ∈ S.children) := ih i (S.smaller i hi) (S.seed i) (S.meets i hi)
    let F : I → A → ℕ := fun i => if hi : i ∈ S.children then Classical.choose (hex i hi) else 0
    have hF (i : I) (hi : i ∈ S.children) :
        G.Augments (R.verts i) (S.seed i) (F i) ∧
          multisetCost c (F i) ≤ augmentationBudget p (R.volume i) (R.exterior i)
            (R.coverage i (S.seed i)) := by
      simpa only [F, dif_pos hi] using Classical.choose_spec (hex i hi)
    refine ⟨S.base + ∑ i ∈ S.children, F i,
      ⟨G.balanced_add S.base_balanced (G.balanced_sum _ _ fun i hi => (hF i hi).1.1),
        ?_, S.attach F fun i hi => (hF i hi).1⟩, ?_⟩
    · intro a ha
      by_cases hbase : 0 < S.base a
      · exact S.base_inside a hbase
      · have hsum : 0 < (∑ i ∈ S.children, F i) a := by
          change 0 < S.base a + (∑ i ∈ S.children, F i) a at ha
          omega
        exact G.inside_sum _ _ _ (fun i hi a ha =>
          let h := (hF i hi).1.2.1 a ha
          ⟨S.subset i hi h.1, S.subset i hi h.2⟩) a hsum
    · rw [multisetCost_add, multisetCost_sum]
      have hs := Finset.sum_le_sum (s := S.children) fun i hi => (hF i hi).2
      have hlocal (i : I) (hi : i ∈ S.children) :
          ((S.prices i).localAndTerminal p + S.seedCost i) +
              augmentationBudget p (R.volume i) (R.exterior i) (R.coverage i (S.seed i)) ≤
            (S.prices i).localAndTerminal p + (S.prices i).seedScore p +
              2 * (S.prices i).exterior + (2 + p.q) * (S.prices i).volume := by
        rw [S.child_volume i hi, S.child_exterior i hi]
        unfold augmentationBudget
        linarith [S.seed_score i hi]
      have hsum := Finset.sum_le_sum (s := S.children) hlocal
      rw [Finset.sum_add_distrib] at hsum
      have hp' := sum_child_charges (exterior := R.exterior w) hp S.partition
      linarith [S.base_cost]

end Network
end
end ATSP
