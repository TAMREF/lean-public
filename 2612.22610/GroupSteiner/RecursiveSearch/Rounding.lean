import GroupSteiner.RecursiveSearch.DAG

/-! Exact positive durations, and the length assigned to the cell of a word.
The rounding error bound is non-strict because a zero gain costs one tick. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

def duration (n U : ℕ) := (n-1) / U + 1

theorem duration_pos (n U : ℕ) : 0 < duration n U := Nat.succ_pos _

theorem duration_bounds (n : ℕ) {U : ℕ} (hu : 0 < U) :
    n ≤ duration n U * U ∧ duration n U * U ≤ n + U := by
  have ha := Nat.div_add_mod (n-1) U
  have hb := Nat.mod_lt (n-1) hu
  unfold duration
  rw [Nat.add_mul, one_mul, Nat.mul_comm _ U]
  omega

theorem duration_eq (n : ℕ) {U : ℕ} (hu : 0 < U) :
    duration n U = max 1 ⌈(n:ℝ) / U⌉₊ := by
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [duration]
    · apply le_trans _ (le_max_right _ _)
      have h := Nat.le_ceil ((n:ℝ) / U)
      rw [div_le_iff₀ hu'] at h
      have hh : n ≤ ⌈(n:ℝ) / U⌉₊ * U := by exact_mod_cast h
      unfold duration
      exact (Nat.div_lt_iff_lt_mul hu).mpr (by omega)
  · apply max_le (duration_pos _ _)
    rw [Nat.ceil_le,div_le_iff₀ hu']
    exact_mod_cast (duration_bounds n hu).1

def answerTicks (P : Params) (U g : ℕ) : ℕ := duration (P.Q * P.L * g) U

theorem answer_zero (P : Params) (U : ℕ) : answerTicks P U 0 = 1 := by
  simp [answerTicks,duration]

def kraft (ell : ℕ) : ℝ := 1 / (2:ℝ)^ell

theorem kraft_pos (ell : ℕ) : 0 < kraft ell := by unfold kraft; positivity
@[simp] theorem kraft_zero : kraft 0 = 1 := by simp [kraft]

variable {ι α γ : Type*} [Fintype ι] [Nonempty ι]

def codeLen (W : ι → α) (i : ι) : ℕ := ⌈-lg (freq W (W i))⌉₊

omit [Nonempty ι] in
theorem codeLen_eq (W : ι → α) (i : ι) :
    codeLen W i = ⌈lg (1 / freq W (W i))⌉₊ := by
  rw [one_div,codeLen]
  unfold lg
  rw [Real.logb_inv]

theorem codeLen_test (W : ι → α) (i : ι) (n : ℕ) :
    codeLen W i ≤ n ↔ Fintype.card ι ≤ 2^n * (fiber W (W i)).card := by
  rw [codeLen_eq,Nat.ceil_le,Real.logb_le_iff_le_rpow two_gt_one
    (one_div_pos.mpr (freq_pos_at W i)),Real.rpow_natCast,one_div,freq, inv_div,
    div_le_iff₀ (fiber_pos_at W i)]
  norm_cast

theorem codeLen_bound (W : ι → α) (i : ι) : codeLen W i ≤ Nat.clog 2 (Fintype.card ι) := by
  rw [codeLen_test]
  have h : 1 ≤ (fiber W (W i)).card := fiber_pos (in_values W i)
  exact (Nat.le_pow_clog (by decide) _).trans (Nat.le_mul_of_pos_right _ h)

theorem codeLen_weight (W : ι → α) (i : ι) : kraft (codeLen W i) ≤ freq W (W i) := by
  have h := (codeLen_test W i _).mp le_rfl
  rw [kraft, freq, div_le_div_iff₀ (by positivity) (pop_pos ι),one_mul,mul_comm]
  exact_mod_cast h

theorem codeLen_mono {W : ι → α} {V : ι → γ} {i : ι}
    (h : ∀ j, W j = W i → V j = V i) : codeLen V i ≤ codeLen W i := by
  have hsub : fiber W (W i) ⊆ fiber V (V i) := fun j hj =>
    mem_fiber.mpr (h j (mem_fiber.mp hj))
  exact (codeLen_test V i _).mpr (((codeLen_test W i _).mp le_rfl).trans
    (Nat.mul_le_mul_left _ (card_le_card hsub)))

omit [Nonempty ι] in
theorem codeLen_eq_of_eq {W : ι → α} {i j : ι} (h : W i = W j) :
    codeLen W i = codeLen W j := by rw [codeLen,codeLen,h]

theorem codeLen_mean (W : ι → α) :
    (rows ι).avg (fun i => (codeLen W i:ℝ)) ≤ 1 + entropy W := by
  rw [entropy, ← (rows ι).const 1, ← Law.add]
  apply Law.mono
  intro i _
  have h : 0 ≤ -lg (freq W (W i)) :=
    neg_nonneg.mpr ((lg_mono (freq_pos_at W i) (freq_le_one W _)).trans_eq lg_one)
  rw [add_comm]
  exact (Nat.ceil_lt_add_one h).le

end GroupSteiner.Search
