/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for DirectedSteiner. See PROVENANCE.md.
Authors: Karn Seth
-/

module
public import DirectedSteiner.Lifting.ErrorSets
import DirectedSteiner.Lifting.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adaptation of Karn Seth's GGKS proof for arbitrary relations. -/
public section
namespace Cslib.Communication.Lifting
open Cslib Cslib.Communication Finset
variable {O : Type}

structure Strategy {n : ℕ} (φ : (Fin n → Bool) → O → Prop) (d : ℕ) where
  Mem : (Fin n → Bool) → Finset (Fin n) → Prop
  nonempty : ∃ σ, Mem σ ∅
  extend : ∀ {σ I}, Mem σ I → I.card ≤ d/46 →
    ∀ J : Finset (Fin n), J.card ≤ d/46 →
      ∃ τ, Mem τ J ∧ ∀ i ∈ I, τ i = σ i
  escape : ∀ {σ I}, Mem σ I → I.card ≤ d/46 → ∀ o,
    ∃ τ, ¬ φ τ o ∧ ∀ i ∈ I, τ i = σ i

/-! ### Median thresholding and subrectangle extraction -/

section TriangleSplit

private theorem exists_median_threshold {X : Type*} {P₀ : Finset X} (hP₀ : P₀.Nonempty)
    (a : X → ℤ) :
    ∃ θ : ℤ,
      P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card ∧
      P₀.card ≤ 2 * (P₀.filter fun x => θ ≤ a x).card := by
  classical
  let T := P₀.image a
  have hT : T.Nonempty := hP₀.image a
  let S := T.filter fun θ => P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card
  have hS : S.Nonempty := by
    refine ⟨T.max' hT, mem_filter.2 ⟨max'_mem T hT, ?_⟩⟩
    have hsub : P₀.filter (fun x => a x ≤ T.max' hT) = P₀ :=
      filter_true_of_mem fun x hx => le_max' T _ (mem_image_of_mem _ hx)
    rw [hsub]
    omega
  -- Choose the minimal threshold achieving at least half of `P₀` below or at `θ`.
  let θ := S.min' hS
  refine ⟨θ, (mem_filter.1 (min'_mem S hS)).2, ?_⟩
  let Plt := P₀.filter fun x => a x < θ
  have hpart : Plt.card + (P₀.filter fun x => θ ≤ a x).card = P₀.card := by
    simpa only [Plt, not_lt] using card_filter_add_card_filter_not (s := P₀) (fun x => a x < θ)
  -- By minimality of `θ`, strictly fewer than half of `P₀` lie strictly below `θ`.
  by_cases hPlt : Plt.Nonempty
  · let Tlt := Plt.image a
    have hTlt : Tlt.Nonempty := hPlt.image a
    let θ' := Tlt.max' hTlt
    obtain ⟨x₀, hx₀, hax₀⟩ := mem_image.1 (max'_mem Tlt hTlt)
    have hθ'_mem_T : θ' ∈ T := mem_image.2 ⟨x₀, (mem_filter.1 hx₀).1, hax₀⟩
    have hθ'_lt : θ' < θ := by
      have hxlt : a x₀ < θ := (mem_filter.1 hx₀).2
      omega
    have hθ'_not_S : θ' ∉ S := fun hm => (not_lt_of_ge (min'_le S θ' hm)) hθ'_lt
    have hPlt_eq : Plt = P₀.filter fun x => a x ≤ θ' := by
      ext x
      simp only [Plt, mem_filter, and_congr_right_iff]
      intro hx
      exact ⟨fun h => le_max' Tlt _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, h⟩, rfl⟩),
        fun h => lt_of_le_of_lt h hθ'_lt⟩
    simp only [S, mem_filter, hθ'_mem_T, true_and, not_le] at hθ'_not_S
    rw [← hPlt_eq] at hθ'_not_S
    omega
  · rw [not_nonempty_iff_eq_empty.1 hPlt, card_empty, zero_add] at hpart
    omega

private theorem exists_subrectangle_of_triangle_union {X Y : Type*}
    {P₀ : Finset X} {Q₀ : Finset Y} (hP₀ : P₀.Nonempty)
    (a₁ a₂ : X → ℤ) (b₁ b₂ : Y → ℤ)
    (hcov : ∀ x ∈ P₀, ∀ y ∈ Q₀, a₁ x < b₁ y ∨ a₂ x < b₂ y) :
    ∃ (useFirst : Bool) (A' : Finset X) (B' : Finset Y),
      A' ⊆ P₀ ∧ B' ⊆ Q₀ ∧ P₀.card ≤ 2 * A'.card ∧ Q₀.card ≤ 2 * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', (if useFirst then a₁ x < b₁ y else a₂ x < b₂ y) := by
  classical
  obtain ⟨θ, hle_θ, hge_θ⟩ := exists_median_threshold hP₀ a₁
  by_cases hQ1 : Q₀.card ≤ 2 * (Q₀.filter fun y => θ < b₁ y).card
  · refine ⟨true, P₀.filter (fun x => a₁ x ≤ θ), Q₀.filter (fun y => θ < b₁ y),
      filter_subset _ _, filter_subset _ _, hle_θ, hQ1, fun x hx y hy => ?_⟩
    simp only [↓reduceIte]
    exact lt_of_le_of_lt (mem_filter.1 hx).2 (mem_filter.1 hy).2
  · have hQpart : (Q₀.filter fun y => θ < b₁ y).card +
        (Q₀.filter fun y => b₁ y ≤ θ).card = Q₀.card := by
      simpa only [not_lt] using card_filter_add_card_filter_not (s := Q₀) (fun y => θ < b₁ y)
    refine ⟨false, P₀.filter (fun x => θ ≤ a₁ x), Q₀.filter (fun y => b₁ y ≤ θ),
      filter_subset _ _, filter_subset _ _, hge_θ, by omega, fun x hx y hy => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx' := mem_filter.1 hx
    have hy' := mem_filter.1 hy
    rcases hcov x hx'.1 y hy'.1 with h1 | h2
    · exact absurd h1 (by omega)
    · exact h2

end TriangleSplit

/-! ### Top-down invariant descent and GGKS lifting theorems -/

section TopDownDescent

private structure GoodState {n m K s : ℕ} (d : ℕ) (φ : (Fin n → Bool) → O → Prop)
    (S : Strategy φ d) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (lift (m := m) φ) s) (v : Fin s) where
  I : Finset (Fin n)
  hI : I.card ≤ d / 46
  α : Fin n → Fin m
  ρ : Fin n → Bool
  hMem : S.Mem ρ I
  P : Finset (Fin n → Fin m)
  hPne : P.Nonempty
  hPsub : P ⊆ univ \ (cumErrors d hK hm D v.val).alice
  hPfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i
  hPdense : IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) Iᶜ P
  Q : Finset (Fin n → Fin m → Bool)
  hQsub : Q ⊆ univ \ (cumErrors d hK hm D v.val).bob
  hQallow : ∀ y ∈ Q, ∀ i ∈ I, y i (α i) = ρ i
  hQcard : 2 ^ (m * n) ≤ 2 ^ (40 * K * d) * Q.card
  hTri : ∀ x ∈ P, ∀ y ∈ Q, D.aliceWeight v x < D.bobWeight v y

private theorem spread_condition {n K d : ℕ} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hd : d ≤ n) :
    16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
  have hd2K : d ≤ 2 ^ K := hd.trans hn
  have hK2K : K ≤ 2 ^ K := (Nat.lt_pow_self (a := 2) (n := K) (by decide)).le
  have h1_le : 1 ≤ 2 ^ K * 2 ^ K :=
    (Nat.one_le_pow K 2 (by decide)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos K))
  have hKd : K * d ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul hK2K hd2K
  have h40 : 40 * K * d + 2 ≤ 42 * (2 ^ K * 2 ^ K) := by nlinarith
  have hnat : 8 * (16 * n * (40 * K * d + 2)) ≤ 3 * 2 ^ (20 * K) := by
    have h13 : 16 * n * (40 * K * d + 2) ≤ 2 ^ (13 * K) :=
      calc 16 * n * (40 * K * d + 2)
          ≤ 16 * 2 ^ K * (42 * (2 ^ K * 2 ^ K)) := by gcongr
        _ = 672 * 2 ^ (3 * K) := by ring
        _ ≤ 2 ^ 10 * 2 ^ (3 * K) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ (10 * K) * 2 ^ (3 * K) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (13 * K) := by
            rw [← pow_add]
            congr 1
            ring
    have hpow : 8 * 2 ^ (13 * K) ≤ 2 ^ (20 * K) := by
      calc 8 * 2 ^ (13 * K) = 2 ^ 3 * 2 ^ (13 * K) := by norm_num
        _ = 2 ^ (3 + 13 * K) := (pow_add 2 3 (13 * K)).symm
        _ ≤ 2 ^ (20 * K) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 8 * (16 * n * (40 * K * d + 2))
        ≤ 8 * 2 ^ (13 * K) := Nat.mul_le_mul_left 8 h13
      _ ≤ 2 ^ (20 * K) := hpow
      _ ≤ 3 * 2 ^ (20 * K) := by omega
  have hR : (8 : ℝ) * (16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)) ≤
      3 * (2 : ℝ) ^ (20 * K) := by
    push_cast
    cast_linarith [hnat]
  linarith

private theorem isDense_mono_rate {n m : ℕ} {τ τ' : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} (h : τ' ≤ τ) (h0 : 0 ≤ τ') (hd : IsDense τ F X) :
    IsDense τ' F X := by
  intro J hJ hJne α
  have h1 := hd J hJ hJne α
  have h2 : τ' ^ J.card ≤ τ ^ J.card := pow_le_pow_left₀ h0 h _
  have h3 : (0 : ℝ) ≤ ((X.filter fun x => ∀ i ∈ J, x i = α i).card : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left h2 h3).trans h1

private theorem exists_fix_blocks_of_card_ge {n m : ℕ}
    (B : Finset (Fin n → Fin m → Bool)) (I : Finset (Fin n))
    (α : Fin n → Fin m) (ρ : Fin n → Bool) (D_Q : ℕ)
    (hBallow : ∀ y ∈ B, ∀ i ∈ I, y i (α i) = ρ i)
    (hBcard : 2 ^ (m * n) ≤ 2 ^ D_Q * B.card) :
    ∃ Yf ⊆ B, (∀ y ∈ Yf, ∀ y' ∈ Yf, ∀ i ∉ Iᶜ, y i = y' i) ∧
      (2 : ℝ) ^ (Iᶜ.card * m) ≤ (2 : ℝ) ^ D_Q * Yf.card := by
  classical
  have hB_eq : allowing B I α ρ = B := filter_true_of_mem hBallow
  obtain ⟨η, _, hYf_card⟩ := exists_fix_blocks B I α ρ
  let Yf := B.filter fun y => ∀ i ∈ I, y i = η i
  rw [hB_eq] at hYf_card
  refine ⟨Yf, filter_subset _ _, fun y hy y' hy' i hi => ?_, ?_⟩
  · simp only [mem_compl, not_not] at hi
    rw [(mem_filter.1 hy).2 i hi, (mem_filter.1 hy').2 i hi]
  · have hsplit : m * n = Iᶜ.card * m + I.card * m := by
      have : Iᶜ.card + I.card = n := by rw [card_compl_add_card, Fintype.card_fin]
      calc m * n = n * m := mul_comm _ _
        _ = (Iᶜ.card + I.card) * m := by rw [this]
        _ = Iᶜ.card * m + I.card * m := add_mul _ _ _
    have h1 : (2 : ℝ) ^ (Iᶜ.card * m) * (2 : ℝ) ^ (I.card * m) ≤
        (2 : ℝ) ^ D_Q * (Yf.card * (2 : ℝ) ^ (m * I.card)) := by
      have hA : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ D_Q * B.card := by exact_mod_cast hBcard
      have hC : (B.card : ℝ) ≤ (Yf.card : ℝ) * (2 : ℝ) ^ (m * I.card) := by
        simpa only [Yf] using hYf_card
      rw [← pow_add, ← hsplit]
      exact hA.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    rw [mul_comm m I.card] at h1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (I.card * m) := by positivity
    nlinarith

private theorem GoodState.q_nonempty {n m K s d : ℕ} {φ : (Fin n → Bool) → O → Prop}
    {S : Strategy φ d} {hK : 1 ≤ K} {hm : m = 2 ^ (1000 * K)}
    {D : TriangleDag (lift (m := m) φ) s} {v : Fin s} (hv : GoodState d φ S hK hm D v) :
    hv.Q.Nonempty := by
  refine card_pos.1 ?_
  by_contra hq0
  simp only [not_lt, Nat.le_zero] at hq0
  have hq := hv.hQcard
  rw [hq0, mul_zero] at hq
  exact absurd hq (not_le_of_gt (Nat.two_pow_pos (m * n)))

private theorem goodState_leaf_false {n K s d : ℕ} {φ : (Fin n → Bool) → O → Prop}
    {S : Strategy φ d} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n)
    {D : TriangleDag (lift (m := 2 ^ (1000 * K)) φ) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {c : O}
    (hcLeaf : ∀ x y, D.aliceWeight v x < D.bobWeight v y → lift (m := 2 ^ (1000 * K)) φ x y c) :
    False := by
  classical
  obtain ⟨ρ', hgood, hρ'⟩ := S.escape hv.hMem hv.hI c
  -- Realize `ρ'` via the full-range lemma on `(hv.P, Yf)` inside the leaf triangle.
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ :=
    exists_fix_blocks_of_card_ge hv.Q hv.I hv.α hv.ρ (40 * K * d) hv.hQallow hv.hQcard
  have hXfix : ∀ x ∈ hv.P, ∀ x' ∈ hv.P, ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x hx i hi, hv.hPfix x' hx' i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    have h2 : (40 * K * d : ℕ) ≤ 40 * K * d + 1 := Nat.le_succ _
    calc 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d : ℕ) + 1 : ℝ)
        ≤ 16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) := by gcongr
      _ ≤ (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := spread_condition hn hK hd
      _ ≤ (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) := by positivity
          linarith
  obtain ⟨x, hxP, y, hyYf, hind⟩ := exists_forall_eq_of_isDense (by positivity) hv.hPne hXfix
    hv.hPdense hYf_fix hYf_card hrD (fun _ i => ρ' i)
  have hyQ : y ∈ hv.Q := hYf_sub hyYf
  have heq : ind x y = ρ' := by
    funext i
    by_cases hi : i ∈ hv.I
    · rw [ind_apply, hv.hPfix x hxP i hi, hv.hQallow y hyQ i hi, hρ' i hi]
    · exact hind i (mem_compl.2 hi)
  have hb : φ (ind x y) c := hcLeaf x y (hv.hTri x hxP y hyQ)
  exact hgood (heq ▸ hb)

private theorem goodState_choose_child {n K s d : ℕ} {φ : (Fin n → Bool) → O → Prop}
    {S : Strategy φ d} {hK : 1 ≤ K}
    {D : TriangleDag (lift (m := 2 ^ (1000 * K)) φ) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ (u : Fin s) (A' : Finset (Fin n → Fin (2 ^ (1000 * K))))
      (B' : Finset (Fin n → Fin (2 ^ (1000 * K)) → Bool)),
      u.val < v.val ∧ A' ⊆ hv.P ∧ B' ⊆ hv.Q ∧ A'.Nonempty ∧
      IsDense ((3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K)) hv.Iᶜ A' ∧
      2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d + 1) * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', D.aliceWeight u x < D.bobWeight u y := by
  obtain ⟨useFirst, A', B', hA'P, hB'Q, hPA', hQB', hAB⟩ :=
    exists_subrectangle_of_triangle_union hv.hPne
      (D.aliceWeight (Fin.castLE v.isLt.le i₁)) (D.aliceWeight (Fin.castLE v.isLt.le i₂))
      (D.bobWeight (Fin.castLE v.isLt.le i₁)) (D.bobWeight (Fin.castLE v.isLt.le i₂))
      (fun x hx y hy => hcov x y (hv.hTri x hx y hy))
  let u : Fin s := if useFirst then Fin.castLE v.isLt.le i₁ else Fin.castLE v.isLt.le i₂
  have hA'ne : A'.Nonempty := by
    refine card_pos.1 ?_
    have := hv.hPne.card_pos
    omega
  have huv : u.val < v.val := by
    dsimp only [u]
    split_ifs
    · exact i₁.isLt
    · exact i₂.isLt
  refine ⟨u, A', B', huv, hA'P, hB'Q, hA'ne, ?_, ?_, ?_⟩
  · have hsub := hv.hPdense.of_subset (τ := (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K))
      (c := 2) (by positivity) (by norm_num) hA'P (by exact_mod_cast hPA')
    have hrate : ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) / 2 = (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
      ring
    rwa [hrate] at hsub
  · calc 2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d) * hv.Q.card := hv.hQcard
      _ ≤ 2 ^ (40 * K * d) * (2 * B'.card) := Nat.mul_le_mul_left _ hQB'
      _ = 2 ^ (40 * K * d + 1) * B'.card := by
          rw [pow_succ]
          ring
  · intro x hx y hy
    have h := hAB x hx y hy
    dsimp only [u]
    cases useFirst <;> simpa using h

private theorem goodState_step_next {n K s d : ℕ} {φ : (Fin n → Bool) → O → Prop}
    {S : Strategy φ d} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n)
    {D : TriangleDag (lift (m := 2 ^ (1000 * K)) φ) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ u : Fin s, u.val < v.val ∧ Nonempty (GoodState d φ S hK rfl D u) := by
  classical
  -- Step 1: Pick a dense subrectangle `A' × B'` contained in a child triangle `u < v`.
  obtain ⟨u, A', B', huv_lt, hA'P, hB'Q, hA'ne, hA'dense, hB'card, hAB'⟩ :=
    goodState_choose_child hv hcov
  have hcumX := (cumErrors_mono d hK rfl D huv_lt).1
  have hcumY := (cumErrors_mono d hK rfl D huv_lt).2
  -- Step 2: Look up each `x ∈ A'`'s dense `a_u`-maximal piece and extend the Duplicator state.
  have hxNode : ∀ x ∈ A', ∃ p : Piece n (2 ^ (1000 * K)),
      AlicePieceWitness K d (D.aliceWeight u) (univ \ (cumErrors d hK rfl D u.val).alice) x p :=
    fun x hx =>
      stepNodeX_lookup_below d hK rfl D fun h => (mem_sdiff.1 (hv.hPsub (hA'P hx))).2 (hcumX h)
  have : Nonempty (Piece n (2 ^ (1000 * K))) := ⟨⟨∅, fun _ => ⟨0, by positivity⟩, ∅⟩⟩
  choose! p₁ hp₁ using hxNode
  have hρ_ext : ∀ x ∈ A', ∃ ρ' : Fin n → Bool,
      S.Mem ρ' (p₁ x).I ∧ ∀ i ∈ hv.I, ρ' i = hv.ρ i := fun x hx =>
    S.extend hv.hMem hv.hI (p₁ x).I (hp₁ x hx).card_le
  choose! ρ' hρ'_spec using hρ_ext
  -- Step 3: Fix Bob's blocks on `hv.I` and use full-range to pick a consistent `(x, y) ∈ A' × B'`.
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ := exists_fix_blocks_of_card_ge B' hv.I hv.α hv.ρ
    (40 * K * d + 1) (fun y hy => hv.hQallow y (hB'Q hy)) hB'card
  have hXfix : ∀ x ∈ A', ∀ x' ∈ A', ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x (hA'P hx) i hi, hv.hPfix x' (hA'P hx') i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    exact (by gcongr : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)).trans (spread_condition hn hK hd)
  obtain ⟨x, hxA', y, hyYf, hind⟩ := exists_forall_eq_of_isDense (by positivity) hA'ne
    hXfix hA'dense hYf_fix hYf_card hrD (fun x i => ρ' x i)
  -- Step 4: Assemble the new `GoodState` at node `u` from `p₁ x` and Bob's suffix fiber above `y`.
  have hyB' : y ∈ B' := hYf_sub hyYf
  have hp := hp₁ x hxA'
  have hy_not_err : y ∉ (cumErrors d hK rfl D (u.val + 1)).bob := fun h =>
    (mem_sdiff.1 (hv.hQsub (hB'Q hyB'))).2 (hcumY h)
  have hy_allow : ∀ i ∈ (p₁ x).I, y i ((p₁ x).α i) = ρ' x i := fun i hi => by
    rw [← hp.fixed x hp.mem i hi]
    by_cases hiv : i ∈ hv.I
    · rw [hv.hPfix x (hA'P hxA') i hiv, hv.hQallow y (hB'Q hyB') i hiv, (hρ'_spec x hxA').2 i hiv]
    · exact hind i (mem_compl.2 hiv)
  refine ⟨u, huv_lt, ⟨{
    I := (p₁ x).I, hI := hp.card_le, α := (p₁ x).α, ρ := ρ' x
    hMem := (hρ'_spec x hxA').1
    P := (p₁ x).P, hPne := hp.nonempty, hPsub := hp.subset, hPfix := hp.fixed
    hPdense := isDense_mono_rate
      (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) by positivity])
      (by positivity) hp.dense
    Q := (univ \ (cumErrors d hK rfl D u.val).bob).filter fun y' =>
      (∀ i ∈ (p₁ x).I, y' i ((p₁ x).α i) = ρ' x i) ∧ D.bobWeight u y ≤ D.bobWeight u y'
    hQsub := filter_subset _ _
    hQallow := fun _ hy' => by
      obtain ⟨_, hallow, _⟩ := mem_filter.1 hy'
      exact hallow
    hQcard := stepNodeY_below d hK rfl D hp.card_le hy_not_err hy_allow
    hTri := fun z hz y' hy' => by
      have h1 := hp.max_weight z hz
      have h2 := hAB' x hxA' y hyB'
      obtain ⟨_, _, h3⟩ := mem_filter.1 hy'
      omega }⟩⟩

private theorem goodState_contradiction {n K s : ℕ} (d : ℕ) {φ : (Fin n → Bool) → O → Prop}
    (S : Strategy φ d) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n)
    (D : TriangleDag (lift (m := 2 ^ (1000 * K)) φ) s)
    (v : Fin s) (hv : GoodState d φ S hK rfl D v) : False := by
  have hmain : ∀ k (v : Fin s), v.val = k → GoodState d φ S hK rfl D v → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hvk hv
      rcases D.step v with ⟨c, hcLeaf⟩ | ⟨i₁, i₂, hcov⟩
      · exact goodState_leaf_false hn hK hd hv hcLeaf
      · obtain ⟨u, huv_lt, ⟨hgood_u⟩⟩ := goodState_step_next hn hK hd hv hcov
        exact ih u.val (hvk ▸ huv_lt) u rfl hgood_u
  exact hmain v.val v rfl hv

private theorem four_mul_le_of_cumError_bound {c u K d M : ℕ} (e s₀ : ℕ)
    (hu : u ≤ 2 ^ (K * d)) (he : 2 + s₀ + K * d ≤ e * K * d)
    (hcum : c * 2 ^ (e * K * d) ≤ u * (2 ^ s₀ * M)) : 4 * c ≤ M := by
  have hpow : 4 * 2 ^ s₀ * 2 ^ (K * d) ≤ 2 ^ (e * K * d) := by
    calc 4 * 2 ^ s₀ * 2 ^ (K * d)
        = 2 ^ (2 + s₀ + K * d) := by
          rw [pow_add, pow_add]
          norm_num
      _ ≤ 2 ^ (e * K * d) := Nat.pow_le_pow_right (by decide) he
  have hmul : (4 * c) * (2 ^ s₀ * 2 ^ (K * d)) ≤ M * (2 ^ s₀ * 2 ^ (K * d)) := by
    calc (4 * c) * (2 ^ s₀ * 2 ^ (K * d))
        = c * (4 * 2 ^ s₀ * 2 ^ (K * d)) := by ring
      _ ≤ c * 2 ^ (e * K * d) := Nat.mul_le_mul_left c hpow
      _ ≤ u * (2 ^ s₀ * M) := hcum
      _ ≤ 2 ^ (K * d) * (2 ^ s₀ * M) := Nat.mul_le_mul_right _ hu
      _ = M * (2 ^ s₀ * 2 ^ (K * d)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private theorem root_dense_sdiff {n K : ℕ}
    {E : Finset (Fin n → Fin (2 ^ (1000 * K)))}
    (hE : 4 * E.card ≤ (2 ^ (1000 * K)) ^ n) :
    IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ (univ \ E) := by
  let m := 2 ^ (1000 * K)
  have hP₀_card : 3 * m ^ n ≤ 4 * (univ \ E).card := by
    have hE' : 4 * E.card ≤ m ^ n := hE
    have h1 : (univ \ E).card + E.card = m ^ n := by
      simpa [m, Fintype.card_fun] using card_sdiff_add_card_eq_card (subset_univ E)
    omega
  have hm_pos : (2 : ℝ) ^ (20 * K) ≤ m := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 20 * K ≤ 1000 * K)
  have hUdense : IsDense ((2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ
      (univ : Finset (Fin n → Fin m)) := by
    rw [compl_empty]
    exact isDense_univ (by positivity) hm_pos _
  have hsub := hUdense.of_subset (c := (4 : ℝ) / 3) (by positivity) (by norm_num)
    (subset_univ (univ \ E)) (by
      have hR : (3 : ℝ) * ((univ : Finset (Fin n → Fin m)).card : ℝ) ≤ 4 * (univ \ E).card := by
        have hmR : (3 * m ^ n : ℝ) ≤ 4 * (univ \ E).card := by exact_mod_cast hP₀_card
        simpa [Fintype.card_fun] using hmR
      linarith)
  have hrate : ((2 : ℝ) ^ (20 * K)) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
    ring
  rwa [hrate] at hsub

theorem triangle_lower {n d s : ℕ}
    {φ : (Fin n → Bool) → O → Prop} (S : Strategy φ d)
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n)
    (D : TriangleDag (lift (m := 2 ^ (1000 * Nat.clog 2 n)) φ) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  classical
  by_contra hs
  push Not at hs
  let K := Nat.clog 2 n
  have hK : 1 ≤ K := Nat.clog_pos (by decide) (by omega)
  have hn : n ≤ 2 ^ K := Nat.le_pow_clog (by decide) n
  let m := 2 ^ (1000 * K)
  -- Bound the cumulative Alice and Bob error sets at the root by `1 / 4` of the domain.
  have hcum := cumErrors_card_le d hn hK (rfl : m = 2 ^ (1000 * K)) D D.root.val
  have hu : D.root.val ≤ 2 ^ (K * d) := (Nat.lt_of_lt_of_le D.root.isLt hs).le
  have hXerr4 : 4 * (cumErrors d hK rfl D D.root.val).alice.card ≤ m ^ n :=
    four_mul_le_of_cumError_bound 10 1 hu (by nlinarith) (by simpa using hcum.1)
  have hYerr4 : 4 * (cumErrors d hK rfl D D.root.val).bob.card ≤ 2 ^ (m * n) :=
    four_mul_le_of_cumError_bound 18 0 hu (by nlinarith) (by simpa using hcum.2)
  -- Construct the initial `GoodState` at `D.root` and derive a contradiction by descent.
  let P₀ : Finset (Fin n → Fin m) := univ \ (cumErrors d hK rfl D D.root.val).alice
  let Q₀ : Finset (Fin n → Fin m → Bool) := univ \ (cumErrors d hK rfl D D.root.val).bob
  have hP₀ne : P₀.Nonempty := card_pos.1 (by
    have h1 : P₀.card + (cumErrors d hK rfl D D.root.val).alice.card = m ^ n := by
      simpa [P₀, Fintype.card_fun] using
        card_sdiff_add_card_eq_card (subset_univ (cumErrors d hK rfl D D.root.val).alice)
    have : 0 < m ^ n := by positivity
    omega)
  have hQ₀_card : 3 * 2 ^ (m * n) ≤ 4 * Q₀.card := by
    have hcard_univ : (univ : Finset (Fin n → Fin m → Bool)).card = 2 ^ (m * n) := by
      simp [← pow_mul, mul_comm]
    have h1 : Q₀.card + (cumErrors d hK rfl D D.root.val).bob.card = 2 ^ (m * n) := by
      simpa [Q₀, hcard_univ] using
        card_sdiff_add_card_eq_card (subset_univ (cumErrors d hK rfl D D.root.val).bob)
    omega
  have hQ₀bound : 2 ^ (m * n) ≤ 2 ^ (40 * K * d) * Q₀.card := by
    have hpow : 2 ≤ 2 ^ (40 * K * d) := Nat.le_self_pow (by nlinarith) 2
    nlinarith
  obtain ⟨σ₀, hσ₀⟩ := S.nonempty
  exact goodState_contradiction d S hn hK hd D D.root
    { I := ∅, hI := by simp, α := fun _ => ⟨0, by positivity⟩, ρ := σ₀
      hMem := hσ₀, P := P₀, hPne := hP₀ne
      hPsub := Subset.rfl, hPfix := by simp, hPdense := root_dense_sdiff hXerr4
      Q := Q₀, hQsub := Subset.rfl, hQallow := by simp, hQcard := hQ₀bound
      hTri := fun x _ y _ => D.rootUniv x y }

end TopDownDescent
end Cslib.Communication.Lifting
