import ATSP.CappedCuts
import Mathlib.Data.Fintype.Prod

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type*} [Fintype V] [Fintype A] (G : Network V A)

/-- Cut pairs allowed by the one-way switch in the connector network. -/
abbrev ConnectorShore (W : Set V) (hub : V) :=
  {S : Set V × Set V // hub ∈ S.1 ∧ S.1 ⊆ S.2 ∧ S.2 ⊆ W}

abbrev ConnectorConstraint (A : Type*) (W capped : Set V) (hub : V) :=
  A ⊕ A ⊕ capped ⊕ ConnectorShore W hub

noncomputable def connectorSlack (g p : A → ℝ) {W capped : Set V} {hub : V} (μ : ℝ) :
    ConnectorConstraint A W capped hub → ℝ
  | .inl a => p a
  | .inr (.inl a) => g a - p a
  | .inr (.inr (.inl v)) => 1 / 2 - G.indegree p v
  | .inr (.inr (.inr S)) => G.connectorCut p (fun a => g a - p a) S.1.1 S.1.2 - μ

noncomputable def connectorSlope (d : A → ℝ) {W capped : Set V} {hub : V} :
    ConnectorConstraint A W capped hub → ℝ
  | .inl a => d a
  | .inr (.inl a) => -d a
  | .inr (.inr (.inl v)) => -G.indegree d v
  | .inr (.inr (.inr S)) => G.incoming d S.1.2 - G.incoming d S.1.1

structure ConnectorFace (g p₀ : A → ℝ) (W capped : Set V) (hub : V) (μ : ℝ)
    (p : A → ℝ) : Prop where
  same_boundary : ∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → p a = p₀ a
  same_divergence : ∀ v, G.divergence p v = G.divergence p₀ v
  slack : ∀ i : ConnectorConstraint A W capped hub, 0 ≤ G.connectorSlack g p μ i

omit [Fintype V] in
theorem connectorSlack_affine (g p d : A → ℝ) (t μ : ℝ) {W capped : Set V} {hub : V}
    (i : ConnectorConstraint A W capped hub) :
    G.connectorSlack g (fun a => p a + t * d a) μ i =
      G.connectorSlack g p μ i + t * G.connectorSlope d i := by
  rcases i with a | a | v | S
  · rfl
  · dsimp [connectorSlack, connectorSlope]
    ring
  · simp only [connectorSlack, connectorSlope, indegree_affine]
    ring
  · have heq : (fun a => g a - (p a + t * d a)) =
        fun a => (g a - p a) + (-t) * d a := by
      funext a
      ring
    simp only [connectorSlack, connectorSlope, connectorCut, heq, incoming_affine]
    ring

theorem ConnectorFace.step {g p₀ p d : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (h : G.ConnectorFace g p₀ W capped hub μ p)
    (hb : ∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → d a = 0)
    (hd : ∀ v, G.divergence d v = 0)
    (ht : ∀ i : ConnectorConstraint A W capped hub, G.connectorSlack g p μ i = 0 →
      0 ≤ G.connectorSlope d i) :
    ∃ t : ℝ, 0 < t ∧ G.ConnectorFace g p₀ W capped hub μ (fun a => p a + t * d a) := by
  classical
  letI : Fintype (ConnectorConstraint A W capped hub) := Fintype.ofFinite _
  obtain ⟨t, ht', hi⟩ := finite_feasible_step h.slack ht
  refine ⟨t, ht', ⟨?_, ?_, fun i => (G.connectorSlack_affine ..).symm ▸ hi i⟩⟩
  · intro a ha
    rw [hb a ha, mul_zero, add_zero]
    exact h.same_boundary a ha
  · intro v
    rw [G.divergence_affine, hd, mul_zero, add_zero, h.same_divergence]

/-- Tight inequalities at a locked point have zero slope along any
feasible positive step. -/
theorem ConnectorFace.slope_zero {g p₀ p d : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (h : G.ConnectorFace g p₀ W capped hub μ p)
    (hlock : ∀ i : ConnectorConstraint A W capped hub, G.connectorSlack g p μ i = 0 →
      ∀ p', G.ConnectorFace g p₀ W capped hub μ p' → G.connectorSlack g p' μ i = 0)
    (hb : ∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → d a = 0)
    (hd : ∀ v, G.divergence d v = 0)
    (ht : ∀ i : ConnectorConstraint A W capped hub, G.connectorSlack g p μ i = 0 →
      0 ≤ G.connectorSlope d i)
    (i : ConnectorConstraint A W capped hub) (hi : G.connectorSlack g p μ i = 0) :
    G.connectorSlope d i = 0 := by
  obtain ⟨t, hpos, hnew⟩ := ConnectorFace.step G h hb hd ht
  have heq := hlock i hi _ hnew
  rw [G.connectorSlack_affine, hi, zero_add] at heq
  exact (mul_eq_zero.mp heq).resolve_left hpos.ne'

omit [Fintype V] in
theorem ConnectorFace.nonneg {g p₀ p : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (h : G.ConnectorFace g p₀ W capped hub μ p) (a : A) : 0 ≤ p a := h.slack (.inl a)

omit [Fintype V] in
theorem ConnectorFace.le_capacity {g p₀ p : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (h : G.ConnectorFace g p₀ W capped hub μ p) (a : A) : p a ≤ g a :=
  sub_nonneg.mp (h.slack (.inr (.inl a)))

omit [Fintype V] in
theorem ConnectorFace.cap {g p₀ p : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (h : G.ConnectorFace g p₀ W capped hub μ p) (v : V) (hv : v ∈ capped) :
    G.indegree p v ≤ 1 / 2 := sub_nonneg.mp (h.slack (.inr (.inr (.inl ⟨v, hv⟩))))

omit [Fintype V] in
theorem ConnectorFace.cut {g p₀ p : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (h : G.ConnectorFace g p₀ W capped hub μ p) (S T : Set V)
    (hs : hub ∈ S) (hst : S ⊆ T) (ht : T ⊆ W) :
    μ ≤ G.connectorCut p (fun a => g a - p a) S T :=
  sub_nonneg.mp (h.slack (.inr (.inr (.inr ⟨(S, T), hs, hst, ht⟩))))

/-- At a locked optimum every tight cut and every tight throughput cap
is tight throughout the face. This point is obtained by midpoint averaging. -/
theorem ConnectorFace.exists_locked {g p₀ p : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (h : G.ConnectorFace g p₀ W capped hub μ p) :
    ∃ p', G.ConnectorFace g p₀ W capped hub μ p' ∧
      ∀ i : ConnectorConstraint A W capped hub, G.connectorSlack g p' μ i = 0 →
        ∀ q, G.ConnectorFace g p₀ W capped hub μ q → G.connectorSlack g q μ i = 0 := by
  classical
  letI : Fintype (ConnectorConstraint A W capped hub) := Fintype.ofFinite _
  let mid := fun (x y : A → ℝ) a => (x a + y a) / 2
  have hmid (x y : A → ℝ) :
      mid x y = fun a => x a + (1 / 2) * (y a - x a) := by
    funext a
    dsimp [mid]
    ring
  have hy (x y : A → ℝ) : (fun a => x a + 1 * (y a - x a)) = y := by
    funext a
    ring
  have hlinear (i : ConnectorConstraint A W capped hub) (x y : A → ℝ) :
      G.connectorSlack g (mid x y) μ i =
        (G.connectorSlack g x μ i + G.connectorSlack g y μ i) / 2 := by
    have hy' := G.connectorSlack_affine g x (fun a => y a - x a) 1 μ i
    rw [hy] at hy'
    rw [hmid, G.connectorSlack_affine]
    linarith
  apply exists_locked_point mid (fun i x => G.connectorSlack g x μ i) ⟨p, h⟩ _ hlinear
    (fun i _ hx => hx.slack i)
  intro x y hx hy'
  refine ⟨?_, ?_, fun i => by rw [hlinear]; linarith [hx.slack i, hy'.slack i]⟩
  · intro a ha
    dsimp [mid]
    rw [hx.same_boundary a ha, hy'.same_boundary a ha]
    ring
  · intro v
    have hydiv := G.divergence_affine x (fun a => y a - x a) 1 v
    rw [hy, hx.same_divergence, hy'.same_divergence] at hydiv
    rw [hmid, G.divergence_affine, hx.same_divergence]
    linarith

end ATSP.Network
