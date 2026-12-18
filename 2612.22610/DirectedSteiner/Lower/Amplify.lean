import DirectedSteiner.Lower.Slack
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-! Section 16. Normalize a trace factorization, remove high trace rows,
and amplify the negative correlation with an even matrix power. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.RankBound

variable {n J Y : Type} [Fintype n] [Fintype J] [Fintype Y]
    [Nonempty J] [Nonempty Y] [DecidableEq n]

def test (A : J → Mat n) (D : J → Y → ℝ) (y : Y) : Mat n :=
  1 - ∑ j, D j y • A j

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem gram (C : Mat n) (h : C.PosDef) : ∃ T : Mat n, C = Tᴴ * T := by
  open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg

/-- For an eigenvalue x and the corresponding diagonal entry q of Q,
the weighted excess above 1+α/4 pays for amplification. Below 1+α/8,
the possible loss is bounded independently of q. -/
private theorem scalar_bound {α x q : ℝ} {l : ℕ} (ha : 0 < α) (ha' : α ≤ 1)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (hq' : q ≤ 2) :
    α / 8 * x ^ l + (1+α/4)^l * ((x-1)*q - α/4*q) / 2 ≤
      (x-1) * x ^ l + 2 * (1+α/8)^l := by
  have h0 : 0 ≤ (1+α/4)^l := by positivity
  have h1 : 0 ≤ (1+α/8)^l := by positivity
  have h2 : 0 ≤ x^l := by positivity
  by_cases hi : 1+α/4 ≤ x
  · have he : 0 ≤ x-1-α/4 := by linarith
    have hq2 := mul_le_mul_of_nonneg_left hq' he
    have hq3 := mul_le_mul_of_nonneg_left hq2 h0
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1+α/4) hi l
    linarith [mul_le_mul_of_nonneg_right hpow he, mul_nonneg ha.le h2]
  · have hneg := mul_nonpos_of_nonpos_of_nonneg (by linarith : x-1-α/4 ≤ 0) hq
    have hq2 := mul_nonpos_of_nonneg_of_nonpos h0 hneg
    by_cases hmid : 1+α/8 ≤ x
    · linarith [mul_nonneg (by linarith : 0 ≤ x-1-α/8) h2]
    · have hpow := pow_le_pow_left₀ hx (le_of_not_ge hmid) l
      linarith [mul_nonneg (by linarith : 0 ≤ x+1-α/8) h2]

private theorem scale_gap {α r : ℝ} {l : ℕ} (ha : 0 < α) (ha' : α ≤ 1)
    (hs : 100 * r < α^2 * (1+α/16)^l) :
    r * (2 * (1+α/8)^l) < (1+α/4)^l * (α/4) := by
  have hb : (1+α/16) * (1+α/8) ≤ 1+α/4 := by nlinarith
  have hp : 0 < (1+α/16)^l := by positivity
  have hq : 0 < (1+α/8)^l := by positivity
  have hsmall : 2*r < (1+α/16)^l * (α/4) := by
    linarith [mul_le_mul_of_nonneg_right (show α^2 ≤ α by nlinarith) hp.le,
      mul_pos ha hp]
  calc
    _ = 2*r * (1+α/8)^l := by ring
    _ < (1+α/16)^l * (α/4) * (1+α/8)^l := mul_lt_mul_of_pos_right hsmall hq
    _ = ((1+α/16)*(1+α/8))^l * (α/4) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb l) (by positivity)

private theorem matrix_bound {α : ℝ} {l : ℕ} (ha : 0 < α) (ha' : α ≤ 1)
    {H Q : Mat n} (hh : H.PosSemidef) (hq : Q.PosSemidef) (hq' : Q.trace ≤ 2) :
    α / 8 * (H ^ l).trace +
      (1+α/4)^l * (((H-1)*Q).trace - α/4 * Q.trace) / 2 ≤
      ((H-1) * H ^ l).trace + Fintype.card n * (2 * (1+α/8)^l) := by
  -- Only diagonal entries of Q in this eigenbasis contribute to the trace.
  let U := hh.1.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Mat n) (star U)
  let e := hh.1.eigenvalues
  have tr (X : Mat n) : (F X).trace = X.trace := by
    unfold F
    rw [Unitary.conjStarAlgAut_star_apply, trace_mul_cycle, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mul]
  have hd : F H = diagonal e := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using!
      hh.1.conjStarAlgAut_star_eigenvectorUnitary
  have hd' : F (H-1) = diagonal (fun i => e i - 1) := by
    rw [map_sub, map_one, hd, ← diagonal_sub, diagonal_one]
  have hpos : (F Q).PosSemidef := hq.conjTranspose_mul_mul_same U.val
  have bound (i : n) : F Q i i ≤ 2 := by
    apply le_trans _ ((tr Q).trans_le hq')
    exact single_le_sum (f := fun j => F Q j j) (fun j _ => hpos.diag_nonneg) (mem_univ i)
  have hi := sum_le_sum (s := univ) fun i _ =>
    scalar_bound (l := l) ha ha' (hh.eigenvalues_nonneg i) hpos.diag_nonneg (bound i)
  rw [← tr (H ^ l), ← tr ((H-1)*Q), ← tr Q, ← tr ((H-1)*H^l),
    map_mul, map_mul, hd', map_pow, hd, diagonal_pow, diagonal_mul_diagonal,
    trace_diagonal, trace_diagonal]
  simp only [trace, diag_apply, diagonal_mul, Pi.pow_apply]
  simp only [sum_add_distrib, ← Finset.mul_sum, ← sum_div, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul] at hi
  rw [mul_left_comm (Fintype.card n : ℝ) 2]
  exact hi

omit [Nonempty J] in
private theorem light_rows (A : J → Mat n) (ha : ∀ j, (A j).PosSemidef)
    (hs : (1 - ∑ j, A j).PosSemidef) :
    ∃ U : Finset J, (Fintype.card J : ℝ) ≤ 2 * U.card ∧
      ∀ j ∈ U, (Fintype.card J : ℝ) * (A j).trace ≤ 2 * Fintype.card n := by
  let keep (j : J) := (Fintype.card J : ℝ) * (A j).trace ≤ 2 * Fintype.card n
  let U := univ.filter keep
  let V := univ \ U
  refine ⟨U, ?_, fun _ hj => (mem_filter.mp hj).2⟩
  have hc : V.card + U.card = Fintype.card J :=
    (card_sdiff_add_card_eq_card (subset_univ U)).trans card_univ
  have half : 2 * V.card ≤ Fintype.card J := by
    obtain h | h := V.eq_empty_or_nonempty
    · simp [h]
    have hv : (V.card:ℝ) * (2 * Fintype.card n) <
        Fintype.card J * (∑ j ∈ V, (A j).trace) := by
      rw [← nsmul_eq_mul, ← sum_const, Finset.mul_sum]
      apply sum_lt_sum_of_nonempty h
      intro j hj
      exact lt_of_not_ge (fun hle => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hle⟩))
    have htrace := hs.trace_nonneg
    rw [trace_sub, trace_one, trace_sum] at htrace
    have hsub := sum_le_sum_of_subset_of_nonneg (f := fun j => (A j).trace)
      (subset_univ V) (fun j _ _ => (ha j).trace_nonneg)
    have hl := hv.trans_le (mul_le_mul_of_nonneg_left (hsub.trans (sub_nonneg.mp htrace))
      (Nat.cast_nonneg _))
    by_contra! hlt
    have hlt' : (Fintype.card J : ℝ) < 2 * V.card := by exact_mod_cast hlt
    linarith [mul_le_mul_of_nonneg_right hlt'.le (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]
  exact_mod_cast (show Fintype.card J ≤ 2 * U.card by omega)

omit [Nonempty J] [Nonempty Y] [Fintype n] [Fintype Y] in
private theorem test_bounds {A : J → Mat n} {D : J → Y → ℝ}
    (ha : ∀ j, (A j).PosSemidef) (hs : (1 - ∑ j, A j).PosSemidef)
    (hd : ∀ j y, |D j y| ≤ 1) (y : Y) :
    (test A D y).PosSemidef ∧ ((2:ℝ) • (1 : Mat n) - test A D y).PosSemidef := by
  have minus := hs.add (posSemidef_sum (x := fun j => (1 - D j y) • A j) univ
    (fun j _ => (ha j).smul (sub_nonneg.mpr (abs_le.mp (hd j y)).2)))
  have plus := hs.add (posSemidef_sum (x := fun j => (1 + D j y) • A j) univ
    (fun j _ => (ha j).smul (by linarith [(abs_le.mp (hd j y)).1])))
  simp only [sub_smul, add_smul, one_smul, sum_sub_distrib, sum_add_distrib] at minus plus
  constructor
  · convert minus using 1
    unfold test
    abel
  · convert plus using 1
    rw [test, two_smul]
    abel

theorem normalize (R : J → Mat n) (B : Y → Mat n)
    (hr : ∀ j, (R j).PosSemidef) (hb : ∀ y, (B y).PosSemidef)
    (hu : ∀ j y, (R j * B y).trace ≤ 1) :
    ∃ (A : J → Mat n) (Q : Y → Mat n),
      (∀ j, (A j).PosSemidef) ∧ (1 - ∑ j, A j).PosSemidef ∧
      (∀ y, (Q y).PosSemidef ∧ (Q y).trace ≤ 2) ∧
      ∀ j y, (Fintype.card J : ℝ) * (A j * Q y).trace = (R j * B y).trace := by
  -- The extra multiple of the identity makes C invertible and contributes
  -- at most one to the trace of each transformed column before division.
  obtain ⟨y₀,_,hmax⟩ := exists_max_image univ (fun y => (B y).trace) univ_nonempty
  let s : ℝ := 1 + (B y₀).trace
  have hs : 0 < s := add_pos_of_pos_of_nonneg one_pos (hb y₀).trace_nonneg
  let C : Mat n := s⁻¹ • (1 : Mat n) + ∑ j, R j
  have hp : C.PosDef := (PosDef.one.smul (inv_pos.mpr hs)).add_posSemidef
    (posSemidef_sum _ fun j _ => hr j)
  obtain ⟨T,hT⟩ := gram C hp
  have ht : IsUnit T := isUnit_of_mul_isUnit_right (hT ▸ hp.isUnit : IsUnit (Tᴴ * T))
  let U := T⁻¹
  have htu : T * U = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp ht)
  have hut : U * T = 1 := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp ht)
  have htu' : Uᴴ * Tᴴ = 1 := by rw [← conjTranspose_mul, htu, conjTranspose_one]
  have hut' : Tᴴ * Uᴴ = 1 := by rw [← conjTranspose_mul, hut, conjTranspose_one]
  let N : ℝ := Fintype.card J
  have hN : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have hpN : 0 < N := lt_of_lt_of_le zero_lt_one hN
  refine ⟨fun j => Uᴴ * R j * U, fun y => N⁻¹ • (T * B y * Tᴴ),
    fun j => (hr j).conjTranspose_mul_mul_same U, ?_, fun y => ?_, fun j y => ?_⟩
  · have hC : Uᴴ * C * U = 1 := by
      rw [hT, ← mul_assoc, htu', one_mul, htu]
    have residual : (C - ∑ j, R j).PosSemidef := by
      unfold C
      rw [add_sub_cancel_right]
      exact PosSemidef.one.smul (inv_nonneg.mpr hs.le)
    have hm := residual.conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub, Matrix.sub_mul, hC, Matrix.mul_sum, Matrix.sum_mul] at hm
    exact hm
  · refine ⟨((hb y).mul_mul_conjTranspose_same T).smul (inv_nonneg.mpr hpN.le), ?_⟩
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ hpN, trace_mul_cycle, ← hT]
    have hs' : s⁻¹ * (B y).trace ≤ 1 := by
      rw [inv_mul_le_iff₀ hs, mul_one]
      exact (hmax y (mem_univ y)).trans (le_add_of_nonneg_left zero_le_one)
    have hsum : (∑ j, (R j * B y).trace) ≤ N := by
      exact (sum_le_sum (s := univ) (g := fun _ => (1:ℝ)) (fun j _ => hu j y)).trans_eq
        (by simp [N])
    unfold C
    rw [Matrix.add_mul, Matrix.smul_mul, one_mul, Matrix.sum_mul, trace_add, trace_smul,
      smul_eq_mul, trace_sum]
    linarith
  · rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_inv_cancel_left₀ hpN.ne',
      ← mul_assoc, ← mul_assoc, mul_assoc _ U T, hut, mul_one, trace_mul_cycle,
      ← mul_assoc, hut', one_mul]

theorem power_test {α : ℝ} {k : ℕ} (ha : 0 < α) (ha' : α ≤ 1)
    (hs : 100 * (Fintype.card n : ℝ) < α^2 * (1+α/16)^(2*k))
    (H Q : Y → Mat n)
    (hh : ∀ y, (H y).PosSemidef ∧ ((2:ℝ) • (1 : Mat n) - H y).PosSemidef)
    (hq : ∀ y, (Q y).PosSemidef ∧ (Q y).trace ≤ 2)
    (hc : α * Fintype.card Y ≤ ∑ y, ((H y - 1) * Q y).trace) :
    α / 8 * (∑ y, (H y ^ (2*k)).trace) <
      ∑ y, ((H y - 1) * H y ^ (2*k)).trace := by
  have hm := sum_le_sum (s := univ) fun y _ =>
    matrix_bound (l := 2*k) ha ha' (hh y).1 (hq y).1 (hq y).2
  simp only [sum_add_distrib, ← Finset.mul_sum, ← sum_div, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul] at hm
  have htr : ∑ y, (Q y).trace ≤ (Fintype.card Y : ℝ) * 2 := by
    exact (sum_le_sum (s := univ) (g := fun _ => (2:ℝ)) fun y _ => (hq y).2).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul])
  have corr : α/2 * Fintype.card Y ≤
      (∑ y, ((H y - 1) * Q y).trace) - α/4 * (∑ y, (Q y).trace) := by
    linarith [mul_le_mul_of_nonneg_left htr ha.le]
  have margin := mul_lt_mul_of_pos_left (scale_gap ha ha' hs)
    (Nat.cast_pos.mpr (Fintype.card_pos (α := Y)) : (0:ℝ) < Fintype.card Y)
  have weight := mul_le_mul_of_nonneg_left corr (by positivity : 0 ≤ (1+α/4)^(2*k))
  linarith only [hm, margin, weight]

theorem amplify {α : ℝ} {k : ℕ} (ha : 0 < α) (ha' : α ≤ 1)
    (hs : 100 * (Fintype.card n : ℝ) < α^2 * (1+α/16)^(2*k))
    (D : J → Y → ℝ) (hd : ∀ j y, |D j y| ≤ 1)
    (R : J → Mat n) (B : Y → Mat n)
    (hr : ∀ j, (R j).PosSemidef) (hb : ∀ y, (B y).PosSemidef)
    (hu : ∀ j y, (R j * B y).trace ≤ 1)
    (hc : ∀ j, (∑ y, D j y * (R j * B y).trace) ≤ -(2*α) * Fintype.card Y) :
    ∃ A : J → Mat n,
      (∀ j, (A j).PosSemidef) ∧ (1 - ∑ j, A j).PosSemidef ∧
      (∀ j, (Fintype.card J : ℝ) * (A j).trace ≤ 2 * Fintype.card n) ∧
      (∀ y, (test A D y).IsHermitian) ∧
      α / 8 * (∑ y, (test A D y ^ (2*k)).trace) <
        ∑ y, ((test A D y - 1) * test A D y ^ (2*k)).trace := by
  obtain ⟨X,Q,hX,hS,hQ,hval⟩ := normalize R B hr hb hu
  obtain ⟨U,hsize,hlight⟩ := light_rows X hX hS
  let A (j : J) := if j ∈ U then X j else 0
  have hA (j : J) : (A j).PosSemidef := by
    unfold A
    split
    · exact hX j
    · exact PosSemidef.zero
  have small (j : J) : (Fintype.card J : ℝ) * (A j).trace ≤ 2 * Fintype.card n := by
    by_cases hj : j ∈ U
    · simpa [A,hj] using hlight j hj
    · simp [A,hj]
  have sumA : (1 - ∑ j, A j).PosSemidef := by
    have h := hS.add (posSemidef_sum (x := X) (univ \ U) fun j _ => hX j)
    rw [sum_sdiff_eq_sub (subset_univ U), sub_add_sub_cancel] at h
    have eq : (∑ j, A j) = ∑ j ∈ U, X j := by
      unfold A
      rw [← sum_filter]
      simp
    rw [eq]
    exact h
  have bounds := test_bounds hA sumA hd
  refine ⟨A,hA,sumA,small,fun y => (bounds y).1.1,
    power_test ha ha' hs (test A D) Q bounds hQ ?_⟩
  -- A retained row contributes its full correlation after rescaling.
  have eq (y : Y) : (Fintype.card J : ℝ) * ((test A D y - 1) * Q y).trace =
      -(∑ j ∈ U, D j y * (R j * B y).trace) := by
    have cut : test A D y - 1 = -(∑ j ∈ U, D j y • X j) := by
      rw [test, sub_right_comm, sub_self, zero_sub]
      simp only [A, smul_ite, smul_zero, ← sum_filter]
      simp
    rw [cut, neg_mul, trace_neg, mul_neg, Matrix.sum_mul, trace_sum, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, mul_left_comm, hval]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := J)) :
    (0:ℝ) < Fintype.card J)
  rw [Finset.mul_sum]
  simp_rw [eq, sum_neg_distrib]
  rw [sum_comm]
  have hsum := sum_le_sum (s := U) (fun j _ => hc j)
  rw [sum_const, nsmul_eq_mul] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_right hsize
    (by positivity : 0 ≤ α * (Fintype.card Y : ℝ))]

end DirectedSteiner.Lower.RankBound
