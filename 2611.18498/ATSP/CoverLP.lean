import ATSP.CappedOptimal
import Mathlib.Data.Fintype.Option

open scoped BigOperators
open Classical

namespace ATSP

/-- A row of a finite rational linear program, expressed by its
evaluation on real variables. -/
def CoverAffine {X : Type} [Fintype X] (f : (X → ℝ) → ℝ) : Prop :=
  ∃ (a : X → ℚ) (b : ℚ), ∀ y, f y = (∑ x, (a x : ℝ) * y x) + (b : ℝ)

/-- Rational linear programming, as imported in the manuscript.
Every row is interpreted as nonnegative slack and the objective
is maximized. A feasible bounded program with rational data attains
its optimum at a rational vector. -/
def CoverLinearProgramming : Prop :=
  ∀ {X J : Type} [Fintype X] [Fintype J]
    (row : J → (X → ℝ) → ℝ) (objective : (X → ℝ) → ℝ),
    (∀ j, CoverAffine (row j)) → CoverAffine objective →
    (∃ y, ∀ j, 0 ≤ row j y) →
    (∃ b, ∀ y, (∀ j, 0 ≤ row j y) → objective y ≤ b) →
    ∃ y : X → ℚ, (∀ j, 0 ≤ row j (fun x => y x)) ∧
      ∀ z, (∀ j, 0 ≤ row j z) → objective z ≤ objective (fun x => y x)

namespace CoverAffine

variable {X : Type} [Fintype X]

theorem coord (x : X) : CoverAffine (fun y : X → ℝ => y x) := by
  refine ⟨fun z => if z = x then 1 else 0, 0, fun y => ?_⟩
  simp only [Rat.cast_zero, add_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem constant (q : ℚ) : CoverAffine (fun _ : X → ℝ => (q : ℝ)) :=
  ⟨fun _ => 0, q, fun _ => by simp⟩

theorem add {f g : (X → ℝ) → ℝ} (hf : CoverAffine f) (hg : CoverAffine g) :
    CoverAffine (fun y => f y + g y) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, k⟩ := hg
  refine ⟨fun x => a x + c x, b + d, fun y => ?_⟩
  simp only [h, k, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem sub {f g : (X → ℝ) → ℝ} (hf : CoverAffine f) (hg : CoverAffine g) :
    CoverAffine (fun y => f y - g y) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, k⟩ := hg
  refine ⟨fun x => a x - c x, b - d, fun y => ?_⟩
  simp only [h, k, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem sum {I : Type} (s : Finset I) {f : I → (X → ℝ) → ℝ}
    (h : ∀ i ∈ s, CoverAffine (f i)) : CoverAffine (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant (X := X) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end CoverAffine

namespace Network

variable {V A : Type} [Fintype A] (G : Network V A)

theorem incoming_coverAffine {X : Type} [Fintype X] {p : A → (X → ℝ) → ℝ}
    (h : ∀ a, CoverAffine (p a)) (S : Set V) :
    CoverAffine (fun y => G.incoming (fun a => p a y) S) := by
  apply CoverAffine.sum Finset.univ
  intro a _
  by_cases ha : G.enters S a
  · simpa only [if_pos ha] using h a
  · simpa only [if_neg ha, Rat.cast_zero] using CoverAffine.constant (X := X) 0

theorem indegree_coverAffine {X : Type} [Fintype X] {p : A → (X → ℝ) → ℝ}
    (h : ∀ a, CoverAffine (p a)) (v : V) :
    CoverAffine (fun y => G.indegree (fun a => p a y) v) := by
  apply CoverAffine.sum Finset.univ
  intro a _
  by_cases ha : G.head a = v
  · simpa only [if_pos ha] using h a
  · simpa only [if_neg ha, Rat.cast_zero] using CoverAffine.constant (X := X) 0

theorem divergence_coverAffine {X : Type} [Fintype X] {p : A → (X → ℝ) → ℝ}
    (h : ∀ a, CoverAffine (p a)) (v : V) :
    CoverAffine (fun y => G.divergence (fun a => p a y) v) := by
  apply CoverAffine.sub _ (G.indegree_coverAffine h v)
  apply CoverAffine.sum Finset.univ
  intro a _
  by_cases ha : G.tail a = v
  · simpa only [if_pos ha] using h a
  · simpa only [if_neg ha, Rat.cast_zero] using CoverAffine.constant (X := X) 0

private theorem incoming_nonneg {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) (S : Set V) :
    0 ≤ G.incoming x S := by
  refine Finset.sum_nonneg fun a _ => ?_
  split <;> first | exact hx _ | exact le_rfl

theorem rational_divergence (p : A → ℚ) (v : V) :
    G.divergence (fun a => (p a : ℝ)) v =
      (↑(G.outdegree p v - G.indegree p v) : ℝ) := by
  simp only [divergence, Rat.cast_sub, indegree, outdegree, ← Rat.coe_castHom, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
  all_goals split <;> simp_all

/-- Instantiate the connector LP with rational rows. This supplies the
rational base flow with the half-unit cut guarantee, using the
optimal-value proof rather than assuming that guarantee. -/
theorem capped_connector_rational [Fintype V] (lp : CoverLinearProgramming)
    (g p₀ : A → ℚ) (W capped : Set V) (hub : V) (hhub : hub ∈ W)
    (hbox : ∀ a, 0 ≤ p₀ a ∧ p₀ a ≤ g a)
    (hcap : ∀ v ∈ capped, G.indegree (fun a => (p₀ a : ℝ)) v ≤ 1 / 2)
    (hflow : ∀ v ∈ W, G.outdegree (fun a => (p₀ a : ℝ)) v ≤
      G.indegree (fun a => (p₀ a : ℝ)) v)
    (hdiv : ∀ v, G.divergence (fun a => (g a : ℝ)) v =
      G.divergence (fun a => (p₀ a : ℝ)) v)
    (hcut : ∀ U : Set V, U.Nonempty → U ⊆ W → 1 / 2 ≤ G.incoming (fun a => (g a : ℝ)) U) :
    ∃ p : A → ℚ, G.ConnectorFace (fun a => (g a : ℝ)) (fun a => (p₀ a : ℝ)) W capped hub (1 / 2)
      (fun a => (p a : ℝ)) := by
  let constraints := ConnectorConstraint A W capped hub ⊕
    ({a : A // ¬ (G.tail a ∈ W ∧ G.head a ∈ W)} × Bool) ⊕ (V × Bool)
  letI : Fintype constraints := Fintype.ofFinite _
  let row : constraints → (Option A → ℝ) → ℝ
    | .inl j => fun y => G.connectorSlack (fun a => g a) (fun a => y (some a)) (y none) j
    | .inr (.inl (a, true)) => fun y => (p₀ a : ℝ) - y (some a)
    | .inr (.inl (a, false)) => fun y => y (some a) - (p₀ a : ℝ)
    | .inr (.inr (v, true)) =>
      fun y => (↑(G.outdegree p₀ v - G.indegree p₀ v) : ℝ) - G.divergence (fun a => y (some a)) v
    | .inr (.inr (v, false)) =>
      fun y => G.divergence (fun a => y (some a)) v - (↑(G.outdegree p₀ v - G.indegree p₀ v) : ℝ)
  have proj (a : A) : CoverAffine (fun y : Option A → ℝ => y (some a)) := CoverAffine.coord _
  have hrow (j : constraints) : CoverAffine (row j) := by
    rcases j with j | ⟨a, b⟩ | ⟨v, b⟩
    · rcases j with a | a | v | S
      · exact CoverAffine.coord _
      · exact (CoverAffine.constant (g a)).sub (CoverAffine.coord _)
      · simpa only [row, connectorSlack, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          (CoverAffine.constant (1 / 2)).sub (G.indegree_coverAffine proj (v : V))
      · exact ((G.incoming_coverAffine (fun a =>
          (CoverAffine.constant (g a)).sub (proj a)) _).add
          (G.incoming_coverAffine proj _)).sub (CoverAffine.coord _)
    · cases b
      · exact (CoverAffine.coord _).sub (CoverAffine.constant _)
      · exact (CoverAffine.constant _).sub (CoverAffine.coord _)
    · cases b
      · exact (G.divergence_coverAffine proj _).sub (CoverAffine.constant _)
      · exact (CoverAffine.constant _).sub (G.divergence_coverAffine proj _)
  have hface (y : Option A → ℝ) :
      (∀ j, 0 ≤ row j y) ↔ G.ConnectorFace (fun a => (g a : ℝ)) (fun a => (p₀ a : ℝ))
        W capped hub (y none) (fun a => y (some a)) := by
    constructor
    · intro hy
      refine ⟨?_, ?_, fun j => hy (.inl j)⟩
      · intro a ha
        have h₁ := hy (.inr (.inl (⟨a, ha⟩, true)))
        have h₂ := hy (.inr (.inl (⟨a, ha⟩, false)))
        dsimp [row] at h₁ h₂
        linarith
      · intro v
        have h₁ := hy (.inr (.inr (v, true)))
        have h₂ := hy (.inr (.inr (v, false)))
        dsimp [row] at h₁ h₂
        rw [G.rational_divergence]
        linarith
    · intro hy j
      rcases j with j | ⟨a, b⟩ | ⟨v, b⟩
      · exact hy.slack j
      · have h := hy.same_boundary a a.2
        cases b <;> simp [row, h]
      · have h := hy.same_divergence v
        rw [G.rational_divergence] at h
        cases b <;> simp [row, h]
  have hstart : ∃ y, ∀ j, 0 ≤ row j y := by
    refine ⟨fun a => a.elim 0 (fun e => p₀ e), (hface _).2 ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩⟩
    intro j
    rcases j with a | a | v | S
    · change (0 : ℝ) ≤ (p₀ a : ℝ)
      exact_mod_cast (hbox a).1
    · change (0 : ℝ) ≤ (g a : ℝ) - (p₀ a : ℝ)
      exact sub_nonneg.mpr (by exact_mod_cast (hbox a).2)
    · exact sub_nonneg.mpr (hcap v v.2)
    · change 0 ≤ G.incoming (fun a => (g a : ℝ) - (p₀ a : ℝ)) S.1.1 +
          G.incoming (fun a => (p₀ a : ℝ)) S.1.2 - 0
      rw [sub_zero]
      exact add_nonneg (G.incoming_nonneg (fun a => sub_nonneg.mpr (by exact_mod_cast (hbox a).2)) _)
        (G.incoming_nonneg (fun a => by exact_mod_cast (hbox a).1) _)
  have hbounded : ∃ b, ∀ y, (∀ j, 0 ≤ row j y) → y none ≤ b := by
    refine ⟨G.incoming (fun a => (g a : ℝ)) W, fun y hy => ?_⟩
    have h := ConnectorFace.cut G ((hface y).1 hy) W W hhub Set.Subset.rfl Set.Subset.rfl
    unfold connectorCut at h
    rw [G.incoming_sub] at h
    linarith
  obtain ⟨y, hy, hopt⟩ := lp row (fun y => y none) hrow (CoverAffine.coord _) hstart hbounded
  have hy' := (hface (fun i => (y i : ℝ))).1 hy
  have hμ : (1 / 2 : ℝ) ≤ (y none : ℝ) := G.optimized_connector_half hhub hy'
    (fun ν p hp => hopt (fun a => a.elim ν p) ((hface _).2 hp)) hflow hdiv hcut
  refine ⟨fun a => y (some a), ⟨hy'.same_boundary, hy'.same_divergence, ?_⟩⟩
  intro j
  rcases j with a | a | v | S
  · exact hy'.slack (.inl a)
  · exact hy'.slack (.inr (.inl a))
  · exact hy'.slack (.inr (.inr (.inl v)))
  · exact sub_nonneg.mpr (hμ.trans (ConnectorFace.cut G hy' _ _ S.2.1 S.2.2.1 S.2.2.2))

end Network
end ATSP
