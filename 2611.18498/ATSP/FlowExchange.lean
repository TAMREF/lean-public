import ATSP.MinCutAtoms
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators
open Classical

namespace ATSP

/-- A positive step preserves a finite family of affine inequalities if
every constraint tight at the current point has nonnegative slope. -/
theorem finite_feasible_step {I : Type*} [Fintype I] {slack slope : I → ℝ}
    (hslack : ∀ i, 0 ≤ slack i) (htight : ∀ i, slack i = 0 → 0 ≤ slope i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ slack i + t * slope i := by
  have hex (s : Finset I) : ∃ t : ℝ, 0 < t ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ t → ∀ i ∈ s, 0 ≤ slack i + u * slope i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert i s his ih =>
      obtain ⟨t, ht, hs⟩ := ih
      by_cases hsi : 0 ≤ slope i
      · refine ⟨t, ht, fun u hu hut j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact add_nonneg (hslack j) (mul_nonneg hu hsi)
        · exact hs u hu hut j hj
      · have hpos : 0 < slack i := lt_of_le_of_ne (hslack i)
          (Ne.symm fun heq => hsi (htight i heq))
        have hneg : 0 < -slope i := neg_pos.mpr (lt_of_not_ge hsi)
        let bound := slack i / (-slope i)
        refine ⟨min t bound, lt_min ht (div_pos hpos hneg), fun u hu hut j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have hh := (le_div_iff₀ hneg).mp (hut.trans (min_le_right ..))
          linarith
        · exact hs u hu (hut.trans (min_le_left ..)) j hj
  obtain ⟨t, ht, h⟩ := hex Finset.univ
  exact ⟨t, ht, fun i => h t ht.le le_rfl i (Finset.mem_univ _)⟩

/-- A nonempty midpoint-closed feasible set has a point where every
zero slack is identically zero on the feasible set. Finiteness of the
constraint family is enough. -/
theorem exists_locked_point {X I : Type*} [Fintype I] {feasible : X → Prop}
    (mid : X → X → X) (slack : I → X → ℝ) (hne : ∃ x, feasible x)
    (hmid : ∀ x y, feasible x → feasible y → feasible (mid x y))
    (hlinear : ∀ i x y, slack i (mid x y) = (slack i x + slack i y) / 2)
    (hnonneg : ∀ i x, feasible x → 0 ≤ slack i x) :
    ∃ x, feasible x ∧ ∀ i, slack i x = 0 → ∀ y, feasible y → slack i y = 0 := by
  have hex (s : Finset I) :
      ∃ x, feasible x ∧ ∀ i ∈ s, slack i x = 0 → ∀ y, feasible y → slack i y = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, by simp⟩
    | insert i s his ih =>
      obtain ⟨x, hx, hlock⟩ := ih
      by_cases h : ∀ y, feasible y → slack i y = 0
      · refine ⟨x, hx, fun j hj hz y hy => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h y hy
        · exact hlock j hj hz y hy
      · push Not at h
        obtain ⟨z, hz, hpos⟩ := h
        refine ⟨mid x z, hmid x z hx hz, fun j hj hzero y hy => ?_⟩
        rw [hlinear] at hzero
        have hzx : slack j x = 0 := by linarith [hnonneg j x hx, hnonneg j z hz]
        have hzz : slack j z = 0 := by linarith [hnonneg j x hx, hnonneg j z hz]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hpos hzz).elim
        · exact hlock j hj hzx y hy
  obtain ⟨x, hx, hl⟩ := hex Finset.univ
  exact ⟨x, hx, fun i => hl i (Finset.mem_univ _)⟩

namespace Network

variable {V A : Type*} [Fintype A] (G : Network V A)

private theorem affine_sum (test : A → Prop) (f d : A → ℝ) (t : ℝ) :
    (∑ a, if test a then f a + t * d a else 0) =
      (∑ a, if test a then f a else 0) + t * (∑ a, if test a then d a else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : test a <;> simp [ha]

theorem incoming_affine (f d : A → ℝ) (t : ℝ) (S : Set V) :
    G.incoming (fun a => f a + t * d a) S = G.incoming f S + t * G.incoming d S :=
  affine_sum (G.enters S) f d t

theorem indegree_affine (f d : A → ℝ) (t : ℝ) (v : V) :
    G.indegree (fun a => f a + t * d a) v = G.indegree f v + t * G.indegree d v :=
  affine_sum (fun a => G.head a = v) f d t

theorem divergence_affine (f d : A → ℝ) (t : ℝ) (v : V) :
    G.divergence (fun a => f a + t * d a) v = G.divergence f v + t * G.divergence d v := by
  unfold divergence indegree outdegree
  rw [affine_sum, affine_sum]
  ring

/-- Constraints used by the upper-cut maximization in one part.
Arcs outside the part's interior retain their old lower-flow values. -/
structure UpperFace [Fintype V] (x f₀ : A → ℝ) (W : Set V) (μ : ℝ) (f : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ f a
  le_capacity : ∀ a, f a ≤ x a
  same_boundary : ∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → f a = f₀ a
  same_divergence : ∀ v, G.divergence f v = G.divergence f₀ v
  cuts : ∀ S : Set V, S.Nonempty → S ⊆ W → μ ≤ G.incoming (fun a => x a - f a) S

private theorem affine_midpoint (test : A → Prop) (f g : A → ℝ) :
    (∑ a, if test a then (f a + g a) / 2 else 0) =
      ((∑ a, if test a then f a else 0) + (∑ a, if test a then g a else 0)) / 2 := by
  simp_rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : test a <;> simp [ha]

private theorem upper_cut_midpoint (x f g : A → ℝ) (S : Set V) :
    G.incoming (fun a => x a - (f a + g a) / 2) S =
      (G.incoming (fun a => x a - f a) S + G.incoming (fun a => x a - g a) S) / 2 := by
  have heq : (fun a => x a - (f a + g a) / 2) =
      fun a => ((x a - f a) + (x a - g a)) / 2 := by
    funext a
    ring
  rw [heq]
  exact affine_midpoint (G.enters S) _ _

theorem UpperFace.midpoint [Fintype V] {x f₀ f g : A → ℝ} {W : Set V} {μ : ℝ}
    (hf : G.UpperFace x f₀ W μ f) (hg : G.UpperFace x f₀ W μ g) :
    G.UpperFace x f₀ W μ (fun a => (f a + g a) / 2) := by
  refine ⟨fun a => by linarith [hf.nonneg a, hg.nonneg a],
    fun a => by linarith [hf.le_capacity a, hg.le_capacity a], ?_, ?_, ?_⟩
  · intro a ha
    rw [hf.same_boundary a ha, hg.same_boundary a ha]
    ring
  · intro v
    have hdiv : G.divergence (fun a => (f a + g a) / 2) v =
        (G.divergence f v + G.divergence g v) / 2 := by
      unfold divergence outdegree indegree
      rw [affine_midpoint, affine_midpoint]
      ring
    rw [hdiv, hf.same_divergence, hg.same_divergence]
    ring
  · intro S hS hW
    rw [G.upper_cut_midpoint]
    linarith [hf.cuts S hS hW, hg.cuts S hS hW]

/-- One feasible point can be chosen whose tight cuts are tight throughout
the upper-cut optimal face. -/
theorem UpperFace.exists_locked [Fintype V] {x f₀ f : A → ℝ} {W : Set V} {μ : ℝ}
    (h : G.UpperFace x f₀ W μ f) :
    ∃ f', G.UpperFace x f₀ W μ f' ∧ ∀ S : Set V, S.Nonempty → S ⊆ W →
      G.incoming (fun a => x a - f' a) S = μ →
      ∀ f'', G.UpperFace x f₀ W μ f'' → G.incoming (fun a => x a - f'' a) S = μ := by
  let shore := {S : Set V // S.Nonempty ∧ S ⊆ W}
  let slack (S : shore) (f' : A → ℝ) := G.incoming (fun a => x a - f' a) S - μ
  have hlinear (S : shore) (f' g : A → ℝ) :
      slack S (fun a => (f' a + g a) / 2) = (slack S f' + slack S g) / 2 := by
    dsimp [slack]
    rw [G.upper_cut_midpoint]
    ring
  obtain ⟨f', hf', hl⟩ := exists_locked_point (fun f' g a => (f' a + g a) / 2) slack
    ⟨f, h⟩ (fun _ _ => UpperFace.midpoint G) hlinear
    (fun S f' hfeasible => sub_nonneg.mpr (hfeasible.cuts S S.2.1 S.2.2))
  exact ⟨f', hf', fun S hS hW hzero f'' hf'' =>
    sub_eq_zero.mp (hl ⟨S, hS, hW⟩ (sub_eq_zero.mpr hzero) f'' hf'')⟩

/-- Make a simultaneous step in the box, fixed-boundary, divergence and
minimum-cut constraints. Tight cuts are the only cuts that constrain
the sign of the step. -/
theorem UpperFace.step [Fintype V] {x f₀ f d : A → ℝ} {W : Set V} {μ : ℝ}
    (h : G.UpperFace x f₀ W μ f)
    (hl : ∀ a, f a = 0 → 0 ≤ d a)
    (hu : ∀ a, f a = x a → d a ≤ 0)
    (hb : ∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → d a = 0)
    (hdiv : ∀ v, G.divergence d v = 0)
    (hc : ∀ S : Set V, S.Nonempty → S ⊆ W → G.incoming (fun a => x a - f a) S = μ →
      G.incoming d S ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ G.UpperFace x f₀ W μ (fun a => f a + t * d a) := by
  let shore := {S : Set V // S.Nonempty ∧ S ⊆ W}
  let slack : A ⊕ A ⊕ shore → ℝ
    | .inl a => f a
    | .inr (.inl a) => x a - f a
    | .inr (.inr S) => G.incoming (fun a => x a - f a) S - μ
  let slope : A ⊕ A ⊕ shore → ℝ
    | .inl a => d a
    | .inr (.inl a) => -d a
    | .inr (.inr S) => -G.incoming d S
  have hslack (i) : 0 ≤ slack i := by
    rcases i with a | a | S
    · exact h.nonneg a
    · exact sub_nonneg.mpr (h.le_capacity a)
    · exact sub_nonneg.mpr (h.cuts S S.2.1 S.2.2)
  have htight (i) : slack i = 0 → 0 ≤ slope i := by
    rcases i with a | a | S
    · exact hl a
    · exact fun hs => neg_nonneg.mpr (hu a (sub_eq_zero.mp hs).symm)
    · exact fun hs => neg_nonneg.mpr (hc S S.2.1 S.2.2 (sub_eq_zero.mp hs))
  obtain ⟨t, ht, hall⟩ := finite_feasible_step hslack htight
  refine ⟨t, ht, ⟨fun a => hall (.inl a), ?_, ?_, ?_, ?_⟩⟩
  · intro a
    have hbox := hall (.inr (.inl a))
    dsimp [slack, slope] at hbox
    linarith
  · intro a ha
    rw [hb a ha, mul_zero, add_zero]
    exact h.same_boundary a ha
  · intro v
    rw [G.divergence_affine, hdiv, mul_zero, add_zero, h.same_divergence]
  · intro S hS hW
    have hcut := hall (.inr (.inr ⟨S, hS, hW⟩))
    change 0 ≤ G.incoming (fun a => x a - f a) S - μ + t * (-G.incoming d S) at hcut
    have heq : (fun a => x a - (f a + t * d a)) =
        fun a => (x a - f a) + (-t) * d a := by
      funext a
      ring
    rw [heq, G.incoming_affine]
    linarith

/-- A feasible exchange increasing a locked optimal shore is impossible.
This is the local contradiction used after rerouting an excursion. -/
theorem UpperFace.no_improving_exchange [Fintype V] {x f₀ f d : A → ℝ} {W S : Set V} {μ : ℝ}
    (h : G.UpperFace x f₀ W μ f)
    (hlock : ∀ f', G.UpperFace x f₀ W μ f' → G.incoming (fun a => x a - f' a) S = μ)
    (hl : ∀ a, f a = 0 → 0 ≤ d a) (hu : ∀ a, f a = x a → d a ≤ 0)
    (hb : ∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → d a = 0)
    (hdiv : ∀ v, G.divergence d v = 0)
    (hc : ∀ T : Set V, T.Nonempty → T ⊆ W → G.incoming (fun a => x a - f a) T = μ →
      G.incoming d T ≤ 0) :
    0 ≤ G.incoming d S := by
  obtain ⟨t, ht, hface⟩ := UpperFace.step G h hl hu hb hdiv hc
  have heq := hlock _ hface
  have hnow := hlock _ h
  have hpoint : (fun a => x a - (f a + t * d a)) =
      fun a => (x a - f a) + (-t) * d a := by
    funext a
    ring
  rw [hpoint, G.incoming_affine, hnow] at heq
  by_contra! hn
  have hp := mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) hn
  linarith

theorem walk_divergence {u v : V} (P : G.Walk u v) (z : V) :
    G.divergence (fun a => (P.counts a : ℝ)) z =
      (if z = u then 1 else 0) - (if z = v then 1 else 0) := by
  have hd := congrArg (fun n : ℕ => (n : ℝ)) (P.degree_identity z)
  push_cast only [Nat.cast_add] at hd
  have hcast (x : V) :
      ((if z = x then 1 else 0 : ℕ) : ℝ) = (if z = x then 1 else 0) := by
    split <;> norm_num
  rw [hcast, hcast] at hd
  unfold divergence
  have hin : G.indegree (fun a => (P.counts a : ℝ)) z =
      (↑(G.indegree (R := ℕ) P.counts z) : ℝ) := by
    unfold indegree
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.head a = z <;> simp [h]
  have hout : G.outdegree (fun a => (P.counts a : ℝ)) z =
      (↑(G.outdegree (R := ℕ) P.counts z) : ℝ) := by
    unfold outdegree
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.tail a = z <;> simp [h]
  rw [hin, hout]
  linarith

theorem walk_incoming_zero {u v : V} (P : G.Walk u v) {S : Set V}
    (h : ∀ a ∈ P.arcs, ¬ G.enters S a) :
    G.incoming (fun a => (P.counts a : ℝ)) S = 0 := by
  unfold incoming
  apply Finset.sum_eq_zero
  intro a _
  by_cases he : G.enters S a
  · have hz : P.counts a = 0 := Nat.eq_zero_of_not_pos
      (fun hpos => h a ((P.counts_pos a).1 hpos) he)
    simp [he, hz]
  · simp [he]

theorem walk_incoming_pos {u v : V} (P : G.Walk u v) {S : Set V}
    (h : ∃ a ∈ P.arcs, G.enters S a) :
    0 < G.incoming (fun a => (P.counts a : ℝ)) S := by
  obtain ⟨a, ha, he⟩ := h
  refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
  · split <;> positivity
  · rw [if_pos he]
    change 0 < (P.counts a : ℝ)
    exact_mod_cast (P.counts_pos a).2 ha

theorem incoming_sub (f d : A → ℝ) (S : Set V) :
    G.incoming (fun a => f a - d a) S = G.incoming f S - G.incoming d S := by
  simpa only [sub_eq_add_neg, neg_one_mul] using G.incoming_affine f d (-1) S

theorem indegree_sub (f d : A → ℝ) (v : V) :
    G.indegree (fun a => f a - d a) v = G.indegree f v - G.indegree d v := by
  simpa only [sub_eq_add_neg, neg_one_mul] using G.indegree_affine f d (-1) v

theorem divergence_sub (f d : A → ℝ) (v : V) :
    G.divergence (fun a => f a - d a) v = G.divergence f v - G.divergence d v := by
  simpa only [sub_eq_add_neg, neg_one_mul] using G.divergence_affine f d (-1) v

theorem walk_incoming_nonneg {u v : V} (P : G.Walk u v) (S : Set V) :
    0 ≤ G.incoming (fun a => (P.counts a : ℝ)) S := by
  refine Finset.sum_nonneg fun a _ => ?_
  split <;> positivity

theorem walk_indegree_nonneg {u v : V} (P : G.Walk u v) (z : V) :
    0 ≤ G.indegree (fun a => (P.counts a : ℝ)) z := by
  refine Finset.sum_nonneg fun a _ => ?_
  split <;> positivity

theorem walk_indegree_zero {u v : V} (P : G.Walk u v) {z : V}
    (h : z ∉ P.vertices) : G.indegree (fun a => (P.counts a : ℝ)) z = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases he : G.head a = z
  · have hz := Nat.eq_zero_of_not_pos fun hpos =>
      h (he ▸ (P.endpoints_mem ((P.counts_pos a).1 hpos)).2)
    simp [he, hz]
  · simp [he]

theorem walk_outdegree_pos {u v : V} (P : G.Walk u v) {a : A} (ha : a ∈ P.arcs) :
    0 < G.outdegree (fun b => (P.counts b : ℝ)) (G.tail a) := by
  refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
  · split <;> positivity
  · rw [if_pos rfl]
    change 0 < (P.counts a : ℝ)
    exact_mod_cast (P.counts_pos a).2 ha

/-- The path exchange in witness normalization. An excursion of the lower
flow would increase the upper capacity of a minimum shore that is tight
throughout the optimal face. -/
theorem UpperFace.no_excursion [Fintype V] {x f₀ f : A → ℝ} {W S : Set V} {μ : ℝ}
    (h : G.UpperFace x f₀ W μ f) (hSW : S ⊆ W)
    (hlock : ∀ f', G.UpperFace x f₀ W μ f' → G.incoming (fun a => x a - f' a) S = μ)
    (hminimal : ∀ T : Set V, T.Nonempty → T ⊆ S →
      G.incoming (fun a => x a - f a) T = μ → T = S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (P : G.Walk u v)
    (hPW : P.vertices ⊆ W) (hP : ∀ a ∈ P.arcs, 0 < f a) :
    P.vertices ⊆ S := by
  let g := fun a => x a - f a
  have hg a : 0 ≤ g a := sub_nonneg.mpr (h.le_capacity a)
  have hS : G.incoming g S = μ := hlock f h
  have hreach := G.minimum_shore_strong hg hSW h.cuts hS hminimal hu hv
  obtain ⟨Q, hQ⟩ := Walk.exists_of_directedReach hreach
  have hQ' (a : A) (ha : a ∈ Q.arcs) : 0 < g a ∧ G.tail a ∈ S ∧ G.head a ∈ S :=
    G.internalSupport_pos.1 (hQ a ha)
  let d := fun a => (Q.counts a : ℝ) - (P.counts a : ℝ)
  have hdiv (z : V) : G.divergence d z = 0 := by
    have heq : d = fun a => (Q.counts a : ℝ) + (-1) * (P.counts a : ℝ) := by
      funext a
      dsimp [d]
      ring
    rw [heq, G.divergence_affine, G.walk_divergence, G.walk_divergence]
    ring
  have hcut (T : Set V) :
      G.incoming d T = G.incoming (fun a => (Q.counts a : ℝ)) T -
        G.incoming (fun a => (P.counts a : ℝ)) T := by
    have heq : d = fun a => (Q.counts a : ℝ) + (-1) * (P.counts a : ℝ) := by
      funext a
      dsimp [d]
      ring
    rw [heq, G.incoming_affine]
    ring
  have hlo (a : A) (ha : f a = 0) : 0 ≤ d a := by
    have hz : P.counts a = 0 := Nat.eq_zero_of_not_pos fun hp =>
      (ne_of_gt (hP a ((P.counts_pos a).1 hp))) ha
    simp [d, hz]
  have hup (a : A) (ha : f a = x a) : d a ≤ 0 := by
    have hz : Q.counts a = 0 := Nat.eq_zero_of_not_pos fun hp => by
      have hn := (hQ' a ((Q.counts_pos a).1 hp)).1
      simp [g, ha] at hn
    simp [d, hz]
  have hboundary (a : A) (ha : ¬ (G.tail a ∈ W ∧ G.head a ∈ W)) : d a = 0 := by
    have hp : P.counts a = 0 := Nat.eq_zero_of_not_pos fun hp => ha (P.inside hPW a hp)
    have hq : Q.counts a = 0 := Nat.eq_zero_of_not_pos fun hq =>
      let hends := (hQ' a ((Q.counts_pos a).1 hq)).2
      ha ⟨hSW hends.1, hSW hends.2⟩
    simp [d, hp, hq]
  have hcuts (T : Set V) (hT : T.Nonempty) (hTW : T ⊆ W)
      (ht : G.incoming g T = μ) : G.incoming d T ≤ 0 := by
    have hq : G.incoming (fun a => (Q.counts a : ℝ)) T = 0 := by
      apply G.walk_incoming_zero Q
      intro a ha he
      have hs := (hQ' a ha).2
      exact he.1 (G.minimum_shore_nested hg h.cuts hSW hTW hS ht hminimal
        ⟨G.head a, hs.2, he.2⟩ hs.1)
    rw [hcut, hq, zero_sub]
    apply neg_nonpos.mpr
    apply Finset.sum_nonneg
    intro a _
    split <;> positivity
  have hnonneg := UpperFace.no_improving_exchange G h hlock hlo hup hboundary hdiv hcuts
  intro w hw
  by_contra hws
  have hpos := G.walk_incoming_pos P (P.has_entering_arc hv ⟨w, hw, hws⟩)
  have hzero := G.walk_incoming_zero Q (fun a ha he => he.1 (hQ' a ha).2.1)
  rw [hcut, hzero] at hnonneg
  linarith

end Network
end ATSP
