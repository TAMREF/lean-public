import ATSP.Lifting
import ATSP.Augmentation

open scoped BigOperators

namespace ATSP.Network

variable {V A Q E I : Type*} [Fintype A]

/-- For each child, its completed seed and augmentation connect every port
in its fiber. Each quotient edge is realized by an actual path in the
retained multigraph. Private attachments are represented by paths to the
real backbone, with private vertices collapsed to the backbone fiber. -/
theorem restoration_attaches (G : Network V A) (K : Network Q E)
    (B : G.Backbone) (base : A → ℕ) (H : E → ℕ) (π : V → Q)
    (s : Finset I) (region : I → Set V) (seed : I → G.Backbone)
    (F : I → A → ℕ) {W : Set V}
    (hseed : ∀ i ∈ s, ∀ a, (seed i).arcs a ≤ (B.arcs + base) a)
    (hF : ∀ i ∈ s, G.Augments (region i) (seed i) (F i))
    (hfiber : ∀ u v, π u = π v →
      u = v ∨ (u ∈ B.vertices ∧ v ∈ B.vertices) ∨
        ∃ i ∈ s, u ∈ region i ∧ v ∈ region i)
    (hrealize : ∀ e, 0 < H e →
      ∃ u v, π u = K.tail e ∧ π v = K.head e ∧ G.weakReach (B.arcs + base) u v)
    (hquotient : ∀ v ∈ W, K.weakReach H (π B.root) (π v)) :
    ∀ v ∈ W, G.weakReach (B.arcs + (base + ∑ i ∈ s, F i)) B.root v := by
  let M := B.arcs + (base + ∑ i ∈ s, F i)
  have hbase a : (B.arcs + base) a ≤ M a := by
    dsimp [M]
    omega
  have hold (v : V) (hv : v ∈ B.vertices) : G.weakReach M B.root v := by
    rcases hv with rfl | hv
    · exact .refl
    · exact G.weakReach_mono
        (fun a => (Nat.le_add_right (B.arcs a) (base a)).trans (hbase a))
        (B.connected v hv)
  have hfiber' (u v : V) (h : π u = π v) : G.weakReach M u v := by
    rcases hfiber u v h with rfl | ⟨hu, hv⟩ | ⟨i, hi, hu, hv⟩
    · exact .refl
    · exact (G.weakReach_symm (hold u hu)).trans (hold v hv)
    · have hle a : ((seed i).arcs + F i) a ≤ M a := by
        have h₁ := hseed i hi a
        have h₂ := sum_arcs_le (F := F) hi a
        dsimp [M]
        simp only [Pi.add_apply] at *
        omega
      have h₁ := G.weakReach_mono hle ((hF i hi).2.2 u hu)
      have h₂ := G.weakReach_mono hle ((hF i hi).2.2 v hv)
      exact (G.weakReach_symm h₁).trans h₂
  exact fun v hv => G.lift_quotient_reach K M H π hfiber'
    (fun e he => by
      obtain ⟨u, w, hu, hw, hr⟩ := hrealize e he
      exact ⟨u, w, hu, hw, G.weakReach_mono hbase hr⟩)
    (hquotient v hv)

/-- The leaf case of augmentation supplies a step from closed walks at
zero cost. The inherited backbone can meet the region away from its root. -/
theorem zero_volume_step (G : Network V A) (R : G.Regions I) (c : A → ℝ)
    (p : Parameters) (w : I) (B : G.Backbone) (W : Finset V)
    (hregion : R.verts w = (↑W : Set V))
    (hzero : R.volume w = 0) (he : R.exterior w = 0) (ha : R.coverage w B = 0)
    (cost_zero : ∀ a, G.tail a ∈ W → G.head a ∈ W → c a = 0)
    {r : V} (hr : r ∈ B.vertices)
    (walks : ∀ v ∈ W, ∃ (P : G.Walk r v) (Q : G.Walk v r),
      P.vertices ⊆ (↑W : Set V) ∧ Q.vertices ⊆ (↑W : Set V)) :
    Nonempty (G.LiftedStep R c p w B) := by
  classical
  obtain ⟨F, hb, hi, hs, hc⟩ := G.zero_cost_spanning walks cost_zero
  have hroot : G.weakReach B.arcs B.root r := by
    rcases hr with h | ht
    · rw [h]
      exact .refl
    · exact B.connected r ht
  let zeroPrice : ChildPrices := ⟨0, 0, 0, 0, 0, 0, 0, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  refine ⟨{
    children := ∅
    seed := fun _ => B
    prices := fun _ => zeroPrice
    seedCost := fun _ => 0
    base := F
    smaller := by simp
    meets := by simp
    subset := by simp
    base_balanced := hb
    base_inside := hregion ▸ hi
    attach := ?_
    partition := by simp [hzero, ha]
    child_volume := by simp
    child_exterior := by simp
    seed_score := by simp
    base_cost := by simp [hc, he, ha]
  }⟩
  intro _ _ v hv
  rw [Finset.sum_empty, add_zero]
  exact (G.weakReach_mono (fun a => Nat.le_add_right (B.arcs a) (F a)) hroot).trans
    (G.weakReach_mono (fun a => Nat.le_add_left (F a) (B.arcs a)) (hs v (show v ∈ (↑W : Set V) from hregion ▸ hv)))

end ATSP.Network

namespace ATSP

/-- The lift pays the original local-circuit costs and at most one
correction per charged terminal passage. Returns through private vertices
are included at their prepaid cost. -/
theorem lifted_base_cost {I : Type*} (s : Finset I) (C : I → ChildPrices) (p : Parameters)
    {exterior coverage liftedLocal terminal liftedTerminal base : ℝ} {seed : I → ℝ}
    {corrections : I → ℝ}
    (hlocal : liftedLocal ≤ ∑ i ∈ s, p.α * ((C i).boundary +
      (C i).diameter * max p.θ (min (C i).t 1)))
    (hterminal : terminal ≤ 2 * (exterior + coverage +
      ∑ i ∈ s, ((C i).boundary + (C i).diameter *
        (p.inflation (C i).f (C i).z (C i).u - p.lambda * (C i).f))))
    (hlift : liftedTerminal ≤ terminal + ∑ i ∈ s, corrections i)
    (hcorrections : ∀ i ∈ s, corrections i ≤ (C i).diameter *
      (4 * max ((1 + p.lambda) * min (C i).t 1 - p.inflation (C i).f (C i).z (C i).u) 0))
    (hbase : base ≤ liftedLocal + liftedTerminal + ∑ i ∈ s, seed i) :
    base ≤ 2 * exterior + 2 * coverage +
      ∑ i ∈ s, ((C i).localAndTerminal p + seed i) := by
  have hs := Finset.sum_le_sum (s := s) hcorrections
  have heq : (∑ i ∈ s, ((C i).localAndTerminal p + seed i)) =
      (∑ i ∈ s, p.α * ((C i).boundary + (C i).diameter * max p.θ (min (C i).t 1))) +
      2 * (∑ i ∈ s, ((C i).boundary + (C i).diameter *
        (p.inflation (C i).f (C i).z (C i).u - p.lambda * (C i).f))) +
      (∑ i ∈ s, (C i).diameter *
        (4 * max ((1 + p.lambda) * min (C i).t 1 - p.inflation (C i).f (C i).z (C i).u) 0)) +
      ∑ i ∈ s, seed i := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ChildPrices.localAndTerminal
    dsimp only
    ring
  rw [heq]
  linarith

end ATSP
