import ATSP.CoverLP
import ATSP.CoverCircuits

open scoped BigOperators
open Classical

namespace ATSP

private theorem affine_rat_midpoint {X : Type} [Fintype X] {f : (X → ℝ) → ℝ}
    (hf : CoverAffine f) (x y : X → ℚ) :
    f (fun a => (↑((x a + y a) / 2) : ℝ)) =
      (f (fun a => (x a : ℝ)) + f (fun a => (y a : ℝ))) / 2 := by
  obtain ⟨c, b, he⟩ := hf
  simp only [he, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  have h (a : X) : (c a : ℝ) * (((x a : ℝ) + (y a : ℝ)) / 2) =
      ((c a : ℝ) * (x a : ℝ)) * (1 / 2) + ((c a : ℝ) * (y a : ℝ)) * (1 / 2) := by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- Choose a rational point of a bounded face at which each tight
constraint is tight throughout the face, including at real points.
For any row that can be slack, rational LP supplies a rational witness
to that slack. Midpoint averaging then retains all such witnesses. -/
theorem cover_rational_locked {X J : Type} [Fintype X] [Fintype J] (lp : CoverLinearProgramming)
    (row : J → (X → ℝ) → ℝ) (haffine : ∀ j, CoverAffine (row j))
    (hstart : ∃ y, ∀ j, 0 ≤ row j y)
    (hbounded : ∀ j, ∃ B, ∀ y, (∀ i, 0 ≤ row i y) → row j y ≤ B) :
    ∃ q : X → ℚ, (∀ j, 0 ≤ row j (fun a => q a)) ∧
      ∀ j, row j (fun a => q a) = 0 → ∀ y, (∀ i, 0 ≤ row i y) → row j y = 0 := by
  obtain ⟨q₀, hq₀, -⟩ := lp row (fun _ => (0 : ℝ)) haffine
    (by simpa using CoverAffine.constant (X := X) 0) hstart ⟨0, fun _ _ => le_rfl⟩
  let feasible (q : X → ℚ) := ∀ j, 0 ≤ row j (fun a => q a)
  let slack (j : J) (q : X → ℚ) := row j (fun a => q a)
  let mid (x y : X → ℚ) := fun a => (x a + y a) / 2
  have hm (j : J) (x y : X → ℚ) :
      slack j (mid x y) = (slack j x + slack j y) / 2 :=
    affine_rat_midpoint (haffine j) x y
  obtain ⟨q, hq, hlock⟩ := exists_locked_point mid slack (feasible := feasible) ⟨q₀, hq₀⟩
    (fun x y hx hy j => by change 0 ≤ slack j (mid x y); rw [hm]; linarith [hx j, hy j])
    hm (fun j _ h => h j)
  refine ⟨q, hq, fun j hj y hy => ?_⟩
  obtain ⟨p, hp, hopt⟩ := lp row (row j) haffine (haffine j) hstart (hbounded j)
  have hz := hlock j hj p hp
  have hle := hopt y hy
  change row j (fun a => (p a : ℝ)) = 0 at hz
  linarith [hy j]

namespace Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

omit [Fintype V] in
theorem rational_incoming (p : A → ℚ) (S : Set V) :
    G.incoming (fun a => (p a : ℝ)) S = (↑(G.incoming p S) : ℝ) := by
  simp only [incoming, ← Rat.coe_castHom, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases he : G.enters S a <;> simp [he]

/-- Optimize the upper minimum cut while fixing boundary values and
divergence. On the optimal face choose a rational locked point, then
cancel cycles by decreasing arc values. Every tight cut at the resulting
point remains locked. -/
theorem cover_upper_optimum (lp : CoverLinearProgramming)
    (x f₀ : A → ℚ) (W : Set V) (hW : W.Nonempty)
    (hbox : ∀ a, 0 ≤ f₀ a ∧ f₀ a ≤ x a) :
    ∃ (μ : ℚ) (f : A → ℚ),
      G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ)) W μ (fun a => (f a : ℝ)) ∧
      G.CoverAcyclic f W ∧
      (∀ value g, G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ)) W value g → value ≤ (μ : ℝ)) ∧
      ∀ S : Set V, S.Nonempty → S ⊆ W →
        G.incoming (fun a => (x a : ℝ) - (f a : ℝ)) S = μ →
        ∀ g, G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ)) W μ g →
          G.incoming (fun a => (x a : ℝ) - g a) S = μ := by
  let shore := {S : Set V // S.Nonempty ∧ S ⊆ W}
  let constraints := A ⊕ A ⊕ ({a : A // ¬(G.tail a ∈ W ∧ G.head a ∈ W)} × Bool) ⊕
    (V × Bool) ⊕ shore
  letI : Fintype constraints := Fintype.ofFinite _
  let row : constraints → (Option A → ℝ) → ℝ
    | .inl a => fun y => y (some a)
    | .inr (.inl a) => fun y => (x a : ℝ) - y (some a)
    | .inr (.inr (.inl (a, true))) => fun y => (f₀ a : ℝ) - y (some a)
    | .inr (.inr (.inl (a, false))) => fun y => y (some a) - (f₀ a : ℝ)
    | .inr (.inr (.inr (.inl (v, true)))) =>
      fun y => (↑(G.outdegree f₀ v - G.indegree f₀ v) : ℝ) - G.divergence (fun a => y (some a)) v
    | .inr (.inr (.inr (.inl (v, false)))) =>
      fun y => G.divergence (fun a => y (some a)) v - (↑(G.outdegree f₀ v - G.indegree f₀ v) : ℝ)
    | .inr (.inr (.inr (.inr S))) =>
      fun y => G.incoming (fun a => (x a : ℝ) - y (some a)) S - y none
  have proj (a : A) : CoverAffine (fun y : Option A → ℝ => y (some a)) := CoverAffine.coord _
  have hr (j : constraints) : CoverAffine (row j) := by
    rcases j with a | a | ⟨a, b⟩ | ⟨v, b⟩ | S
    · exact proj a
    · exact (CoverAffine.constant (x a)).sub (proj a)
    · cases b
      · exact (proj a).sub (CoverAffine.constant (f₀ a))
      · exact (CoverAffine.constant (f₀ a)).sub (proj a)
    · cases b
      · exact (G.divergence_coverAffine proj v).sub (CoverAffine.constant _)
      · exact (CoverAffine.constant _).sub (G.divergence_coverAffine proj v)
    · exact (G.incoming_coverAffine (fun a => (CoverAffine.constant (x a)).sub (proj a)) S).sub
        (CoverAffine.coord none)
  have hface (y : Option A → ℝ) :
      (∀ j, 0 ≤ row j y) ↔ G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ))
        W (y none) (fun a => y (some a)) := by
    constructor
    · intro hy
      refine ⟨fun a => hy (.inl a), fun a => sub_nonneg.mp (hy (.inr (.inl a))), ?_, ?_, ?_⟩
      · intro a ha
        have h₁ := hy (.inr (.inr (.inl (⟨a, ha⟩, true))))
        have h₂ := hy (.inr (.inr (.inl (⟨a, ha⟩, false))))
        dsimp [row] at h₁ h₂
        linarith
      · intro v
        have h₁ := hy (.inr (.inr (.inr (.inl (v, true)))))
        have h₂ := hy (.inr (.inr (.inr (.inl (v, false)))))
        dsimp [row] at h₁ h₂
        rw [G.rational_divergence]
        linarith
      · intro S hS hsub
        exact sub_nonneg.mp (hy (.inr (.inr (.inr (.inr ⟨S, hS, hsub⟩)))))
    · intro hy j
      rcases j with a | a | ⟨a, b⟩ | ⟨v, b⟩ | S
      · exact hy.nonneg a
      · exact sub_nonneg.mpr (hy.le_capacity a)
      · have he := hy.same_boundary a a.2
        cases b <;> simp [row, he]
      · have he := hy.same_divergence v
        rw [G.rational_divergence] at he
        cases b <;> simp [row, he]
      · exact sub_nonneg.mpr (hy.cuts S S.2.1 S.2.2)
  have hstart : ∃ y, ∀ j, 0 ≤ row j y := by
    refine ⟨fun o => o.elim 0 (fun a => f₀ a),
      (hface _).2 ⟨fun a => ?_, fun a => ?_, fun _ _ => rfl, fun _ => rfl, ?_⟩⟩
    · change (0 : ℝ) ≤ (f₀ a : ℝ)
      exact_mod_cast (hbox a).1
    · change (f₀ a : ℝ) ≤ (x a : ℝ)
      exact_mod_cast (hbox a).2
    · intro S _ _
      change 0 ≤ G.incoming (fun a => (x a : ℝ) - (f₀ a : ℝ)) S
      refine Finset.sum_nonneg fun a _ => ?_
      split
      · exact sub_nonneg.mpr (by exact_mod_cast (hbox a).2)
      · exact le_rfl
  have hbounded : ∃ B, ∀ y, (∀ j, 0 ≤ row j y) → y none ≤ B := by
    refine ⟨G.incoming (fun a => (x a : ℝ)) W, fun y hy => ?_⟩
    have h := (hface y).1 hy
    exact (h.cuts W hW Set.Subset.rfl).trans
      (G.incoming_mono fun a _ => sub_le_self _ (h.nonneg a))
  obtain ⟨y, hy, hopt⟩ := lp row (fun y => y none) hr (CoverAffine.coord none) hstart hbounded
  let μ := y none
  let fixed : constraints ⊕ Bool → (Option A → ℝ) → ℝ
    | .inl j => row j
    | .inr true => fun z => (μ : ℝ) - z none
    | .inr false => fun z => z none - (μ : ℝ)
  have hfixed (z : Option A → ℝ) :
      (∀ j, 0 ≤ fixed j z) ↔ (∀ j, 0 ≤ row j z) ∧ z none = (μ : ℝ) := by
    constructor
    · intro h
      exact ⟨fun j => h (.inl j), le_antisymm
        (sub_nonneg.mp (h (.inr true))) (sub_nonneg.mp (h (.inr false)))⟩
    · rintro ⟨h, he⟩ (j | b)
      · exact h j
      · cases b <;> simp [fixed, he]
  have hfixed_affine (j) : CoverAffine (fixed j) := by
    rcases j with j | b
    · exact hr j
    · cases b
      · exact (CoverAffine.coord none).sub (CoverAffine.constant μ)
      · exact (CoverAffine.constant μ).sub (CoverAffine.coord none)
  have hx (a : A) : (0 : ℝ) ≤ (x a : ℝ) := by exact_mod_cast ((hbox a).1.trans (hbox a).2)
  have hbound_rows (j) : ∃ B, ∀ z, (∀ i, 0 ≤ fixed i z) → fixed j z ≤ B := by
    let M := ∑ a, (x a : ℝ)
    refine ⟨2 * M + |(μ : ℝ)|, fun z hz => ?_⟩
    obtain ⟨h, he⟩ := (hfixed z).1 hz
    have hf := (hface z).1 h
    have hMx (a : A) : (x a : ℝ) ≤ M :=
      Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ _)
    have hM : 0 ≤ M := Finset.sum_nonneg fun a _ => hx a
    rcases j with j | b
    · rcases j with a | a | ⟨a, b⟩ | ⟨v, b⟩ | S
      · exact ((hf.le_capacity a).trans (hMx a)).trans (by linarith [abs_nonneg (μ : ℝ)])
      · change (x a : ℝ) - z (some a) ≤ _
        linarith [hMx a, hf.nonneg a, abs_nonneg (μ : ℝ)]
      · have h := hf.same_boundary a a.2
        cases b <;> simp [fixed, row, h] <;> positivity
      · have h := hf.same_divergence v
        rw [G.rational_divergence] at h
        cases b <;> simp [fixed, row, h] <;> positivity
      · have hs : G.incoming (fun a => (x a : ℝ) - z (some a)) S ≤ M := by
          refine Finset.sum_le_sum fun a _ => ?_
          split
          · exact sub_le_self _ (hf.nonneg a)
          · exact hx a
        change G.incoming (fun a => (x a : ℝ) - z (some a)) S - z none ≤ _
        linarith [neg_le_abs (μ : ℝ)]
    · cases b <;> simp [fixed, he] <;> positivity
  obtain ⟨q, hq, hlock⟩ := cover_rational_locked lp fixed hfixed_affine
    ⟨fun a => (y a : ℝ), (hfixed _).2 ⟨hy, rfl⟩⟩ hbound_rows
  obtain ⟨hqr, hqμ⟩ := (hfixed _).1 hq
  let p := fun a => q (some a)
  have hp : G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ)) W μ (fun a => (p a : ℝ)) :=
    hqμ ▸ (hface (fun i => (q i : ℝ))).1 hqr
  have hp0 (a : A) : 0 ≤ p a := by exact_mod_cast hp.nonneg a
  obtain ⟨f, hf, hboundary, hcycle, hacyc⟩ := G.cover_cancel_cycles p hp0 W
  have hle (a : A) : (f a : ℝ) ≤ (p a : ℝ) := by exact_mod_cast (hf a).2
  have hfaceF : G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ)) W μ (fun a => (f a : ℝ)) := by
    refine ⟨fun a => by exact_mod_cast (hf a).1,
      fun a => (hle a).trans (hp.le_capacity a), ?_, ?_, ?_⟩
    · intro a ha
      rw [hboundary a ha]
      exact hp.same_boundary a ha
    · intro v
      have hdiv := G.rational_divergence (fun a => p a - f a) v
      rw [show (fun a => (↑(p a - f a) : ℝ)) = (fun a => (p a : ℝ) - (f a : ℝ)) from
        funext fun a => Rat.cast_sub .., G.divergence_sub, ← hcycle v, sub_self, Rat.cast_zero] at hdiv
      linarith [hp.same_divergence v]
    · intro S hS hsub
      exact (hp.cuts S hS hsub).trans (G.incoming_mono fun a _ => sub_le_sub_left (hle a) _)
  refine ⟨μ, f, hfaceF, hacyc, ?_, ?_⟩
  · intro value g hg
    exact hopt (fun a => a.elim value g) ((hface _).2 hg)
  · intro S hS hsub hs g hg
    let j : constraints ⊕ Bool := .inl (.inr (.inr (.inr (.inr ⟨S, hS, hsub⟩))))
    have hpeq : G.incoming (fun a => (x a : ℝ) - (p a : ℝ)) S = μ := by
      apply le_antisymm _ (hp.cuts S hS hsub)
      rw [← hs]
      exact G.incoming_mono fun a _ => sub_le_sub_left (hle a) _
    have hzero : fixed j (fun a => (q a : ℝ)) = 0 := by
      change G.incoming (fun a => (x a : ℝ) - (p a : ℝ)) S - (q none : ℝ) = 0
      linarith
    have hz := hlock j hzero (fun a => a.elim (μ : ℝ) g)
      ((hfixed _).2 ⟨(hface _).2 hg, rfl⟩)
    exact sub_eq_zero.mp hz

/-- Select an inclusion-minimal shore attaining the optimal upper cut. -/
theorem cover_minimum_atom {x f₀ f : A → ℝ} {W : Set V} {μ : ℝ}
    (hW : W.Nonempty) (hp : G.UpperFace x f₀ W μ f)
    (hopt : ∀ value g, G.UpperFace x f₀ W value g → value ≤ μ) :
    ∃ S : Set V, S.Nonempty ∧ S ⊆ W ∧ G.incoming (fun a => x a - f a) S = μ ∧
      ∀ T : Set V, T.Nonempty → T ⊆ S → G.incoming (fun a => x a - f a) T = μ → T = S := by
  let shore := {S : Set V // S.Nonempty ∧ S ⊆ W}
  letI : Fintype shore := Fintype.ofFinite _
  let cap (S : shore) := G.incoming (fun a => x a - f a) S
  have hne : (Finset.univ : Finset shore).Nonempty :=
    ⟨⟨W, hW, Set.Subset.rfl⟩, Finset.mem_univ _⟩
  obtain ⟨minS, -, hmin⟩ := Finset.exists_min_image Finset.univ cap hne
  have htight : cap minS = μ := by
    refine le_antisymm (hopt _ f ⟨hp.nonneg, hp.le_capacity, hp.same_boundary, hp.same_divergence, ?_⟩)
      (hp.cuts minS minS.2.1 minS.2.2)
    intro S hS hsub
    exact hmin ⟨S, hS, hsub⟩ (Finset.mem_univ _)
  let tight := Finset.univ.filter fun S : shore => cap S = μ
  let size (S : Set V) := (Finset.univ.filter fun v => v ∈ S).card
  obtain ⟨S, hS, hsize⟩ := Finset.exists_min_image tight (fun S : shore => size S)
    (show tight.Nonempty from ⟨minS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htight⟩⟩)
  have hScap := (Finset.mem_filter.mp hS).2
  have hminimal (T : Set V) (hT : T.Nonempty) (hsub : T ⊆ S.1)
      (he : G.incoming (fun a => x a - f a) T = μ) : T = S.1 := by
    let U : shore := ⟨T, hT, hsub.trans S.2.2⟩
    have hs : size S ≤ size T := hsize U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have hsub' : (Finset.univ.filter fun v => v ∈ T) ⊆
        (Finset.univ.filter fun v => v ∈ S.1) := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hv).2⟩
    have hEq := Finset.eq_of_subset_of_card_le hsub' hs
    ext v
    simpa using Finset.ext_iff.mp hEq v
  exact ⟨S, S.2.1, S.2.2, hScap, hminimal⟩

/-- Reoptimization inside a small upper atom gives at least one half
unit of lower incoming capacity at every nonempty shore. The old upper
boundary and divergence are retained. -/
theorem cover_small_atom (lp : CoverLinearProgramming) (x g : A → ℚ)
    (W : Set V) (hW : W.Nonempty)
    (hbox : ∀ a, 0 ≤ g a ∧ g a ≤ x a)
    (hflow : ∀ v ∈ W, G.outdegree (fun a => (g a : ℝ)) v ≤ G.indegree (fun a => (g a : ℝ)) v)
    (hsmall : G.incoming (fun a => (g a : ℝ)) W < 1 / 2)
    (hcut : ∀ S : Set V, S.Nonempty → S ⊆ W → 1 ≤ G.incoming (fun a => (x a : ℝ)) S) :
    ∃ p : A → ℚ, (∀ a, 0 ≤ p a ∧ p a ≤ x a) ∧
      (∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → p a = g a) ∧
      (∀ v, G.divergence (fun a => (p a : ℝ)) v = G.divergence (fun a => (g a : ℝ)) v) ∧
      G.CoverAcyclic p W ∧
      ∀ S : Set V, S.Nonempty → S ⊆ W → 1 / 2 ≤ G.incoming (fun a => x a - p a) S := by
  obtain ⟨μ, p, hp, hac, hopt, hlock⟩ := G.cover_upper_optimum lp x g W hW hbox
  let upper (a : A) := (p a : ℝ)
  let lower (a : A) := (x a : ℝ) - (p a : ℝ)
  obtain ⟨S, hS, hSW, hScap, hminimal⟩ := G.cover_minimum_atom hW hp hopt
  have hpflow (v : V) (hv : v ∈ W) : G.outdegree upper v ≤ G.indegree upper v := by
    have hd := hp.same_divergence v
    unfold divergence at hd
    linarith [hflow v hv]
  have hcomp : G.incoming upper S ≤ G.incoming upper W := by
    apply G.cut_le_of_no_excursion hp.nonneg hSW hpflow
    intro a ha ht hh hout v hv hreach
    obtain ⟨Q, hQ⟩ := Walk.exists_of_directedReach hreach
    let P := Walk.cons a Q
    have hsupport (b : A) (hb : b ∈ P.arcs) : 0 < upper b ∧ G.tail b ∈ W := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨ha, hSW ht⟩
      · have h := G.internalSupport_pos.1 (hQ b hb)
        exact ⟨h.1, h.2.1⟩
    have hPW : P.vertices ⊆ W := P.vertices_subset (hSW hv) (fun b hb => (hsupport b hb).2)
    have hex := UpperFace.no_excursion G hp hSW (hlock S hS hSW hScap)
      hminimal ht hv P hPW (fun b hb => (hsupport b hb).1)
    exact hout (hex (Or.inr Q.start_mem))
  have hboundaryCut : G.incoming upper W = G.incoming (fun a => (g a : ℝ)) W := by
    unfold incoming
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases he : G.enters W a
    · rw [if_pos he, if_pos he]
      exact hp.same_boundary a (fun h => he.1 h.1)
    · simp [he]
  have hμ : (1 / 2 : ℝ) ≤ (μ : ℝ) := by
    have hx := hcut S hS hSW
    change G.incoming (fun a => (x a : ℝ) - upper a) S = (μ : ℝ) at hScap
    rw [G.incoming_sub] at hScap
    rw [hboundaryCut] at hcomp
    linarith
  refine ⟨p, fun a => ⟨by exact_mod_cast hp.nonneg a, by exact_mod_cast hp.le_capacity a⟩,
    fun a ha => by exact_mod_cast hp.same_boundary a ha, hp.same_divergence, hac, ?_⟩
  intro T hT hsub
  have h := hμ.trans (hp.cuts T hT hsub)
  rw [show (fun a => (x a : ℝ) - (p a : ℝ)) = (fun a => (↑(x a - p a) : ℝ)) from
    funext fun a => (Rat.cast_sub ..).symm, G.rational_incoming] at h
  have hhalf : (↑(1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  rw [← hhalf] at h
  exact_mod_cast h

/-- Decreasing lower flow by cancelling cycles preserves the witness.
The removed circulation can use only neutral arcs, since the witness
support has nondecreasing rank. -/
theorem cover_cancel_witness (x f : A → ℚ) (rank : V → ℕ) (B W : Set V)
    (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ))) :
    ∃ p : A → ℚ, G.Witness rank B (fun a => (x a : ℝ)) (fun a => (p a : ℝ)) ∧
      (∀ a, p a ≤ f a) ∧
      (∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → p a = f a) ∧
      G.CoverAcyclic p W ∧
      ∀ v, G.divergence (fun a => (p a : ℝ)) v = G.divergence (fun a => (f a : ℝ)) v := by
  obtain ⟨p, hp, hboundary, hcancel, hacyc⟩ := G.cover_cancel_cycles f
    (fun a => by exact_mod_cast hf.nonneg a) W
  let removed (a : A) := (f a : ℝ) - (p a : ℝ)
  have hnonneg (a : A) : 0 ≤ removed a := sub_nonneg.mpr (by exact_mod_cast (hp a).2)
  have hdiv (v : V) : G.divergence removed v = 0 := by
    change G.divergence (fun a => (f a : ℝ) - (p a : ℝ)) v = 0
    rw [show (fun a => (f a : ℝ) - (p a : ℝ)) = (fun a => (↑(f a - p a) : ℝ)) from
      funext fun a => (Rat.cast_sub ..).symm, G.rational_divergence, ← hcancel v, sub_self, Rat.cast_zero]
  have hbal : G.Balanced removed := fun v => (sub_eq_zero.mp (hdiv v)).symm
  have hpLe (a : A) : (p a : ℝ) ≤ (f a : ℝ) := by exact_mod_cast (hp a).2
  have hp0 (a : A) : (0 : ℝ) ≤ (p a : ℝ) := by exact_mod_cast (hp a).1
  have horder (a : A) (ha : 0 < removed a) : rank (G.tail a) ≤ rank (G.head a) := by
    by_contra! hn
    have hz := hf.backward a hn
    dsimp [removed] at ha
    linarith [hp0 a]
  have hneutral (a : A) (ha : 0 < removed a) : rank (G.head a) ≤ rank (G.tail a) := by
    have hr := G.cover_positive_arc_return hnonneg hbal ha
    have hrank {u v : V}
        (h : G.directedReach (G.internalSupport removed Set.univ) u v) :
        rank u ≤ rank v := by
      induction h with
      | refl => exact le_rfl
      | tail _ hs ih =>
        obtain ⟨e, he, rfl, rfl⟩ := hs
        exact ih.trans (horder e (G.internalSupport_pos.1 he).1)
    exact hrank hr
  refine ⟨p, ⟨hp0, fun a => (hpLe a).trans (hf.le_flow a), ?_, ?_, ?_⟩,
    fun a => (hp a).2, hboundary, hacyc, ?_⟩
  · intro a ha
    have he : (p a : ℝ) = (f a : ℝ) := by
      apply le_antisymm (hpLe a)
      by_contra! h
      exact (not_lt_of_ge (hneutral a (sub_pos.mpr h))) ha
    exact he.trans (hf.forward a ha)
  · intro a ha
    exact le_antisymm ((hpLe a).trans_eq (hf.backward a ha)) (hp0 a)
  · intro v hv
    have h := hdiv v
    change G.divergence (fun a => (f a : ℝ) - (p a : ℝ)) v = 0 at h
    rw [G.divergence_sub] at h
    linarith [hf.divergence_nonneg v hv]
  · intro v
    have h := hdiv v
    change G.divergence (fun a => (f a : ℝ) - (p a : ℝ)) v = 0 at h
    rw [G.divergence_sub] at h
    linarith

/-- The primary objective of witness normalization. A boundary arc
may be counted for both parts it joins. -/
noncomputable def witnessBoundary {I : Type} [Fintype I] (part : I → Set V) (f : A → ℝ) : ℝ :=
  ∑ i, (G.incoming f (part i) + G.incoming f (part i)ᶜ)

theorem cover_primary_witness {I : Type} [Fintype I] (lp : CoverLinearProgramming)
    (x witness : A → ℚ) (rank : V → ℕ) (B : Set V) (part : I → Set V)
    (hw : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (witness a : ℝ))) :
    ∃ f : A → ℚ, G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)) ∧
      G.CoverAcyclic f Set.univ ∧
      ∀ p, G.Witness rank B (fun a => (x a : ℝ)) p →
        G.witnessBoundary part (fun a => (f a : ℝ)) ≤ G.witnessBoundary part p := by
  let lo (a : A) : ℚ := if rank (G.tail a) < rank (G.head a) then x a else 0
  let hi (a : A) : ℚ := if rank (G.head a) < rank (G.tail a) then 0 else x a
  let constraints := A ⊕ A ⊕ {v : V // v ∉ B}
  letI : Fintype constraints := Fintype.ofFinite _
  let row : constraints → (A → ℝ) → ℝ
    | .inl a => fun p => p a - (lo a : ℝ)
    | .inr (.inl a) => fun p => (hi a : ℝ) - p a
    | .inr (.inr v) => fun p => G.divergence p v
  have haff (j : constraints) : CoverAffine (row j) := by
    rcases j with a | a | v
    · exact (CoverAffine.coord a).sub (CoverAffine.constant (lo a))
    · exact (CoverAffine.constant (hi a)).sub (CoverAffine.coord a)
    · exact G.divergence_coverAffine CoverAffine.coord v
  have hx (a : A) : (0 : ℝ) ≤ (x a : ℝ) := (hw.nonneg a).trans (hw.le_flow a)
  have hface (p : A → ℝ) : (∀ j, 0 ≤ row j p) ↔ G.Witness rank B (fun a => (x a : ℝ)) p := by
    constructor
    · intro h
      have hLo (a : A) : (lo a : ℝ) ≤ p a := sub_nonneg.mp (h (.inl a))
      have hHi (a : A) : p a ≤ (hi a : ℝ) := sub_nonneg.mp (h (.inr (.inl a)))
      have hp0 (a : A) : 0 ≤ p a := le_trans (by
        dsimp [lo]
        split <;> first | exact hx a | exact Rat.cast_nonneg.mpr le_rfl) (hLo a)
      have hpX (a : A) : p a ≤ (x a : ℝ) := (hHi a).trans (by
        dsimp [hi]
        split
        · simpa using hx a
        · exact le_rfl)
      refine ⟨hp0, hpX, ?_, ?_, fun v hv => h (.inr (.inr ⟨v, hv⟩))⟩
      · intro a he
        exact le_antisymm (hpX a) (by simpa [lo, he] using hLo a)
      · intro a he
        exact le_antisymm (by simpa [hi, he] using hHi a) (hp0 a)
    · intro h j
      rcases j with a | a | v
      · change 0 ≤ p a - (lo a : ℝ)
        by_cases he : rank (G.tail a) < rank (G.head a)
        · simp [lo, he, h.forward a he]
        · simp [lo, he, h.nonneg a]
      · change 0 ≤ (hi a : ℝ) - p a
        by_cases he : rank (G.head a) < rank (G.tail a)
        · simp [hi, he, h.backward a he]
        · simpa [hi, he] using sub_nonneg.mpr (h.le_flow a)
      · exact h.divergence_nonneg v v.2
  have hobj : CoverAffine (fun p : A → ℝ => - G.witnessBoundary part p) := by
    have hsum : CoverAffine (fun p : A → ℝ => G.witnessBoundary part p) := by
      unfold witnessBoundary
      exact CoverAffine.sum Finset.univ fun i _ =>
        (G.incoming_coverAffine CoverAffine.coord (part i)).add
          (G.incoming_coverAffine CoverAffine.coord (part i)ᶜ)
    simpa using (CoverAffine.constant (X := A) 0).sub hsum
  have hbd : ∃ b, ∀ p, (∀ j, 0 ≤ row j p) → - G.witnessBoundary part p ≤ b := by
    refine ⟨0, fun p hp => neg_nonpos.mpr ?_⟩
    have hh := (hface p).1 hp
    unfold witnessBoundary
    refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
    all_goals
      refine Finset.sum_nonneg fun a _ => ?_
      split <;> first | exact hh.nonneg a | exact le_rfl
  obtain ⟨f, hf, hopt⟩ := lp row _ haff hobj ⟨_, (hface _).2 hw⟩ hbd
  obtain ⟨p, hp, hle, -, hacyc, -⟩ := G.cover_cancel_witness x f rank B Set.univ ((hface _).1 hf)
  refine ⟨p, hp, hacyc, fun g hg => ?_⟩
  have hpf : G.witnessBoundary part (fun a => (p a : ℝ)) ≤ G.witnessBoundary part (fun a => (f a : ℝ)) := by
    unfold witnessBoundary
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
    all_goals exact G.incoming_mono fun a _ => by exact_mod_cast hle a
  have ho := hopt g ((hface g).2 hg)
  linarith

end Network
end ATSP

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A I : Type} [Fintype A] [Fintype I] (G : Network V A)

/-- Join changes made independently to the internal arcs of disjoint
parts. Each local boundary and each divergence equation is preserved. -/
theorem cover_join_internal (part : I → Set V) (f : A → ℚ) (q : I → A → ℚ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hboundary : ∀ i a, ¬(G.tail a ∈ part i ∧ G.head a ∈ part i) → q i a = f a)
    (hdiv : ∀ i v, G.divergence (fun a => (q i a : ℝ)) v = G.divergence (fun a => (f a : ℝ)) v) :
    ∃ g : A → ℚ,
      (∀ i a, G.tail a ∈ part i → G.head a ∈ part i → g a = q i a) ∧
      (∀ a, (∀ i, ¬(G.tail a ∈ part i ∧ G.head a ∈ part i)) → g a = f a) ∧
      (∀ i a, G.tail a ∈ part i ∨ G.head a ∈ part i → g a = q i a) ∧
      (∀ a, g a = f a + ∑ i, (q i a - f a)) ∧
      ∀ v, G.divergence (fun a => (g a : ℝ)) v = G.divergence (fun a => (f a : ℝ)) v := by
  classical
  let g (a : A) := f a + ∑ i, (q i a - f a)
  have hin (i : I) (a : A) (ht : G.tail a ∈ part i) (hh : G.head a ∈ part i) :
      g a = q i a := by
    unfold g
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hj
      rw [hboundary j a (fun h => Set.disjoint_left.mp (hdisj i j (Ne.symm hj)) ht h.1), sub_self]
    · simp
  have hout (a : A) (ha : ∀ i, ¬(G.tail a ∈ part i ∧ G.head a ∈ part i)) : g a = f a := by
    simp [g, hboundary, ha]
  refine ⟨g, hin, hout, ?_, fun _ => rfl, ?_⟩
  · intro i a ha
    by_cases hi : G.tail a ∈ part i ∧ G.head a ∈ part i
    · exact hin i a hi.1 hi.2
    · have hn : ∀ j, ¬(G.tail a ∈ part j ∧ G.head a ∈ part j) := by
        intro j hj
        by_cases he : i = j
        · exact hi (he ▸ hj)
        · rcases ha with ha | ha
          · exact Set.disjoint_left.mp (hdisj i j he) ha hj.1
          · exact Set.disjoint_left.mp (hdisj i j he) ha hj.2
      exact (hout a hn).trans (hboundary i a (hn i)).symm
  · intro v
    have hd (endpoint : A → V) :
        (∑ a, if endpoint a = v then (g a : ℝ) else 0) =
          (∑ a, if endpoint a = v then (f a : ℝ) else 0) +
            ∑ i, ((∑ a, if endpoint a = v then (q i a : ℝ) else 0) -
              ∑ a, if endpoint a = v then (f a : ℝ) else 0) := by
      have hg (a : A) : (g a : ℝ) = (f a : ℝ) + ∑ i, ((q i a : ℝ) - (f a : ℝ)) := by
        simp only [g, ← Rat.coe_castHom, map_add, map_sum, map_sub]
      simp only [hg, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := (Finset.univ : Finset I)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : endpoint a = v <;> simp [h]
    unfold divergence
    rw [outdegree, outdegree, indegree, indegree, hd, hd]
    have hQ (i : I) :
        (∑ a, if G.tail a = v then (q i a : ℝ) else 0) -
          (∑ a, if G.tail a = v then (f a : ℝ) else 0) =
        (∑ a, if G.head a = v then (q i a : ℝ) else 0) -
          (∑ a, if G.head a = v then (f a : ℝ) else 0) := by
      have h := hdiv i v
      unfold divergence outdegree indegree at h
      linarith
    simp_rw [hQ]
    ring

end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I] (G : Network V A)

/-- The same lower witness attains the primary optimum and every
part's upper optimum. Its chosen atoms have connected upper support
and exclude lower excursions inside the surrounding part. -/
theorem cover_normalized_parts (lp : CoverLinearProgramming) (x witness : A → ℚ)
    (rank : V → ℕ) (B : Set V) (part : I → Set V)
    (hW : ∀ i, (part i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hRank : ∀ i u v, u ∈ part i → v ∈ part i → rank u = rank v)
    (hw : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (witness a : ℝ))) :
    ∃ (f : A → ℚ) (atom : I → Set V),
      G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)) ∧ G.CoverAcyclic f Set.univ ∧
      (∀ p, G.Witness rank B (fun a => (x a : ℝ)) p →
        G.witnessBoundary part (fun a => (f a : ℝ)) ≤ G.witnessBoundary part p) ∧
      ∀ i, (atom i).Nonempty ∧ atom i ⊆ part i ∧
        (∀ T : Set V, T.Nonempty → T ⊆ part i →
          G.incoming (fun a => (x a : ℝ) - (f a : ℝ)) (atom i) ≤
            G.incoming (fun a => (x a : ℝ) - (f a : ℝ)) T) ∧
        (∀ u ∈ atom i, ∀ v ∈ atom i,
          G.directedReach (G.internalSupport (fun a => (x a : ℝ) - (f a : ℝ)) (atom i)) u v) ∧
        ∀ u ∈ atom i, ∀ v ∈ atom i, ∀ P : G.Walk u v, P.vertices ⊆ part i →
          (∀ a ∈ P.arcs, 0 < f a) → P.vertices ⊆ atom i := by
  classical
  obtain ⟨f₀, hf₀, -, hmin⟩ := G.cover_primary_witness lp x witness rank B part hw
  have hbox (a : A) : 0 ≤ f₀ a ∧ f₀ a ≤ x a :=
    ⟨by exact_mod_cast hf₀.nonneg a, by exact_mod_cast hf₀.le_flow a⟩
  choose μ q hq _ hopt hlock using fun i => G.cover_upper_optimum lp x f₀ (part i) (hW i) hbox
  have hboundary (i : I) (a : A) (ha : ¬(G.tail a ∈ part i ∧ G.head a ∈ part i)) :
      q i a = f₀ a := by exact_mod_cast (hq i).same_boundary a ha
  obtain ⟨g, hgIn, hgOut, hgIncident, -, hgDiv⟩ := G.cover_join_internal part f₀ q hdisj hboundary
    (fun i => (hq i).same_divergence)
  have hg0 (a : A) : (0 : ℝ) ≤ g a ∧ (g a : ℝ) ≤ x a := by
    by_cases hi : ∃ i, G.tail a ∈ part i ∧ G.head a ∈ part i
    · obtain ⟨i, ht, hh⟩ := hi
      rw [hgIn i a ht hh]
      exact ⟨(hq i).nonneg a, (hq i).le_capacity a⟩
    · rw [hgOut a (fun i ha => hi ⟨i, ha⟩)]
      exact ⟨hf₀.nonneg a, hf₀.le_flow a⟩
  have hgNeutral (a : A) (ha : rank (G.tail a) ≠ rank (G.head a)) : g a = f₀ a :=
    hgOut a (fun i h => ha (hRank i _ _ h.1 h.2))
  have hg : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (g a : ℝ)) :=
    ⟨fun a => (hg0 a).1, fun a => (hg0 a).2,
      fun a ha => by rw [hgNeutral a ha.ne]; exact hf₀.forward a ha,
      fun a ha => by rw [hgNeutral a ha.ne']; exact hf₀.backward a ha,
      fun v hv => by rw [hgDiv v]; exact hf₀.divergence_nonneg v hv⟩
  have hgBoundary (i : I) (a : A)
      (ha : G.enters (part i) a ∨ G.enters (part i)ᶜ a) : g a = f₀ a := by
    apply hgOut
    intro j hj
    by_cases he : i = j
    · subst j
      rcases ha with ha | ha
      · exact ha.1 hj.1
      · exact ha.2 hj.2
    · rcases ha with ha | ha
      · exact Set.disjoint_left.mp (hdisj i j he) ha.2 hj.2
      · exact Set.disjoint_left.mp (hdisj i j he) (by simpa using ha.1) hj.1
  have hgObj : G.witnessBoundary part (fun a => (g a : ℝ)) =
      G.witnessBoundary part (fun a => (f₀ a : ℝ)) := by
    unfold witnessBoundary
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) ?_ ?_
    · unfold incoming
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : G.enters (part i) a
      · simp [ha, hgBoundary i a (Or.inl ha)]
      · simp [ha]
    · unfold incoming
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : G.enters (part i)ᶜ a
      · simp [ha, hgBoundary i a (Or.inr ha)]
      · simp [ha]
  obtain ⟨f, hf, hfg, -, hacyc, hfd⟩ := G.cover_cancel_witness x g rank B Set.univ hg
  have hle (a : A) : (f a : ℝ) ≤ g a := by exact_mod_cast hfg a
  have hObjLe : G.witnessBoundary part (fun a => (f a : ℝ)) ≤
      G.witnessBoundary part (fun a => (g a : ℝ)) :=
    Finset.sum_le_sum fun i _ => add_le_add (G.incoming_mono (fun a _ => hle a))
      (G.incoming_mono (fun a _ => hle a))
  have hObj := le_antisymm hObjLe ((hgObj.trans_le (hmin _ hf)))
  have hfBoundary (i : I) (a : A)
      (ha : G.enters (part i) a ∨ G.enters (part i)ᶜ a) : f a = g a := by
    have strictCut (S : Set V) (hs : G.enters S a) (hh : (f a : ℝ) < g a) :
        G.incoming (fun b => (f b : ℝ)) S < G.incoming (fun b => (g b : ℝ)) S := by
      apply Finset.sum_lt_sum
      · intro b _
        split
        · exact hle b
        · exact le_rfl
      · exact ⟨a, Finset.mem_univ _, by simpa only [if_pos hs] using hh⟩
    apply le_antisymm (hfg a)
    by_contra! hn
    have hh : (f a : ℝ) < g a := by exact_mod_cast hn
    have hcontra : G.witnessBoundary part (fun a => (f a : ℝ)) <
        G.witnessBoundary part (fun a => (g a : ℝ)) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact add_le_add (G.incoming_mono (fun b _ => hle b)) (G.incoming_mono (fun b _ => hle b))
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        rcases ha with ha | ha
        · exact add_lt_add_of_lt_of_le (strictCut _ ha hh) (G.incoming_mono (fun b _ => hle b))
        · exact add_lt_add_of_le_of_lt (G.incoming_mono (fun b _ => hle b)) (strictCut _ ha hh)
    exact (ne_of_lt hcontra) hObj
  let localFlow (i : I) (a : A) : ℝ :=
    if G.tail a ∈ part i ∧ G.head a ∈ part i then f a else f₀ a
  have hLocalCut (i : I) (S : Set V) (hS : S ⊆ part i) :
      G.incoming (fun a => (x a : ℝ) - localFlow i a) S =
        G.incoming (fun a => (x a : ℝ) - (f a : ℝ)) S := by
    unfold incoming
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases he : G.enters S a
    · by_cases ht : G.tail a ∈ part i
      · simp [he, localFlow, ht, hS he.2]
      · have h := hfBoundary i a (Or.inl ⟨ht, hS he.2⟩)
        have h' := hgBoundary i a (Or.inl ⟨ht, hS he.2⟩)
        simp [he, localFlow, ht, h.trans h']
    · simp [he]
  have hLocalFace (i : I) : G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ))
      (part i) (μ i : ℝ) (localFlow i) := by
    refine ⟨?_, ?_, fun a ha => by simp [localFlow, ha], ?_, ?_⟩
    · intro a
      unfold localFlow
      split
      · exact hf.nonneg a
      · exact hf₀.nonneg a
    · intro a
      unfold localFlow
      split
      · exact hf.le_flow a
      · exact hf₀.le_flow a
    · intro v
      by_cases hv : v ∈ part i
      · have he (endpoint : A → V)
            (h : ∀ a, endpoint a = v → G.tail a = v ∨ G.head a = v) :
            (∑ a, if endpoint a = v then localFlow i a else 0) =
              ∑ a, if endpoint a = v then (f a : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : endpoint a = v
          · have hfEq : ¬(G.tail a ∈ part i ∧ G.head a ∈ part i) → f a = f₀ a := by
              intro hn
              have hc : G.enters (part i) a ∨ G.enters (part i)ᶜ a := by
                rcases h a ha with h₁ | h₁
                · exact Or.inr ⟨by simpa [h₁] using hv, fun hm => hn ⟨h₁ ▸ hv, hm⟩⟩
                · exact Or.inl ⟨fun hm => hn ⟨hm, h₁ ▸ hv⟩, h₁ ▸ hv⟩
              exact (hfBoundary i a hc).trans (hgBoundary i a hc)
            by_cases hb : G.tail a ∈ part i ∧ G.head a ∈ part i
            · simp [localFlow, ha, hb]
            · simp [localFlow, ha, hb, hfEq hb]
          · simp [ha]
        unfold divergence indegree outdegree
        rw [he G.head (fun a h => Or.inr h), he G.tail (fun a h => Or.inl h)]
        exact (hfd v).trans (hgDiv v)
      · have he (endpoint : A → V)
            (h : ∀ a, endpoint a = v → G.tail a = v ∨ G.head a = v) :
            (∑ a, if endpoint a = v then localFlow i a else 0) =
              ∑ a, if endpoint a = v then (f₀ a : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : endpoint a = v
          · have hn : ¬(G.tail a ∈ part i ∧ G.head a ∈ part i) := by
              intro hm
              rcases h a ha with ht | hh
              · exact hv (ht ▸ hm.1)
              · exact hv (hh ▸ hm.2)
            simp [localFlow, ha, hn]
          · simp [ha]
        unfold divergence indegree outdegree
        rw [he G.head (fun _ h => Or.inr h), he G.tail (fun _ h => Or.inl h)]
    · intro S hS hsub
      rw [hLocalCut i S hsub]
      apply ((hq i).cuts S hS hsub).trans
      apply G.incoming_mono
      intro a ha
      rw [← hgIncident i a (Or.inr (hsub ha.2))]
      exact sub_le_sub_left (hle a) _
  choose atom ha hsub hcut hminimal using fun i => G.cover_minimum_atom (hW i) (hLocalFace i) (hopt i)
  refine ⟨f, atom, hf, hacyc, fun p hp => hObjLe.trans (hgObj.trans_le (hmin p hp)), fun i => ?_⟩
  have hcap := hcut i
  rw [hLocalCut i _ (hsub i)] at hcap
  have hminCut (S : Set V) (hS : S.Nonempty) (hsubS : S ⊆ part i) :
      (μ i : ℝ) ≤ G.incoming (fun a => (x a : ℝ) - (f a : ℝ)) S := by
    rw [← hLocalCut i S hsubS]
    exact (hLocalFace i).cuts S hS hsubS
  refine ⟨ha i, hsub i, fun S hS hSS => hcap.trans_le (hminCut S hS hSS), ?_, ?_⟩
  · intro u hu v hv
    apply G.minimum_shore_strong (fun a => sub_nonneg.mpr (hf.le_flow a)) (hsub i) hminCut hcap
      (fun T hT hTS hEq => hminimal i T hT hTS ((hLocalCut i T (hTS.trans (hsub i))).trans hEq)) hu hv
  · intro u hu v hv P hP hp
    have hlocked : ∀ r, G.UpperFace (fun a => (x a : ℝ)) (fun a => (f₀ a : ℝ))
        (part i) (μ i : ℝ) r → G.incoming (fun a => (x a : ℝ) - r a) (atom i) = μ i := by
      apply hlock i (atom i) (ha i) (hsub i)
      apply le_antisymm _ ((hq i).cuts (atom i) (ha i) (hsub i))
      apply le_trans _ (hcut i).le
      rw [hLocalCut i _ (hsub i)]
      exact G.incoming_mono fun a ha => by
        rw [← hgIncident i a (Or.inr (hsub i ha.2))]
        exact sub_le_sub_left (hle a) _
    apply UpperFace.no_excursion G (hLocalFace i) (hsub i) hlocked (hminimal i) hu hv P hP
    intro a ha
    have he := P.endpoints_mem ha
    have hm : G.tail a ∈ part i ∧ G.head a ∈ part i := ⟨hP he.1, hP he.2⟩
    simp only [localFlow, if_pos hm]
    exact_mod_cast hp a ha

end ATSP.Network
