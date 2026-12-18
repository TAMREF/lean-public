import GroupSteiner.Main.Rational

/-! The asymptotic convention in the introduction is max(1, log₂ x).
The integer bound remains meaningful also for zero or one group. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Search Tour

def digits (n : ℕ) := Nat.log 2 n + 1

def logFactor (n : ℕ) := max 1 (lg (n:ℝ))

theorem digits_le (n : ℕ) : digits n ≤ n+1 := Nat.succ_le_succ (Nat.log_le_self _ _)

theorem digits_pos (n : ℕ) : 0 < digits n := Nat.succ_pos _

theorem digits_log (n : ℕ) : (digits n:ℝ) ≤ 2*logFactor n := by
  have h₁ : (1:ℝ) ≤ logFactor n := le_max_left ..
  by_cases hz : n = 0
  · subst n; simp [digits,logFactor]
  have he := lg_mono (a:=(2:ℝ)^(Nat.log 2 n)) (b:=(n:ℝ)) (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 hz)
  rw [lg_pow_two] at he
  have h₂ := he.trans (le_max_right 1 _)
  rw [digits,Nat.cast_add,Nat.cast_one]
  change (Nat.log 2 n:ℝ)+1 ≤ 2*max 1 (lg (n:ℝ))
  unfold logFactor at h₁
  linarith only [h₁,h₂]

def roundsConstant : ℕ := 4 * (2*A*1024) * 24
def approxConstant : ℕ := 2048*roundsConstant*4

theorem b_digits {n : ℕ} (hn : 0 < n) : (params n).b ≤ 24*digits n := by
  have h := param_log hn
  have hc := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  unfold digits
  omega

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G]

omit [Fintype E] in
theorem Network.rounds_le (N : Network V E G) :
    N.rounds ≤ roundsConstant * digits (Fintype.card V) * digits (Fintype.card G) := by
  have h (a n : ℕ) (h : a ≤ 24*n) : 4*(2*A*(1024*a)) ≤ roundsConstant*n := by
    unfold roundsConstant
    linarith only [Nat.mul_le_mul_left (4*(2*A*1024)) h]
  exact Nat.mul_le_mul_right (digits (Fintype.card G)) (h _ _ (b_digits N.size_pos))

omit [Fintype E] in
theorem Network.rounds_log (N : Network V E G) :
    (2048:ℝ)*N.rounds ≤ approxConstant * logFactor (Fintype.card V) *
      logFactor (Fintype.card G) := by
  have h : (N.rounds:ℝ) ≤ (roundsConstant:ℝ) * digits (Fintype.card V) * digits (Fintype.card G) :=
    by exact_mod_cast N.rounds_le
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2048)).trans
  calc
    _ ≤ 2048*(roundsConstant*(2*logFactor (Fintype.card V))*(2*logFactor (Fintype.card G))) := by
      have hg : (0:ℝ) ≤ logFactor (Fintype.card G) := le_trans zero_le_one (le_max_left ..)
      have hv : (0:ℝ) ≤ logFactor (Fintype.card V) := le_trans zero_le_one (le_max_left ..)
      gcongr <;> exact digits_log _
    _ = _ := by unfold approxConstant; push_cast; ring

variable [DecidableEq G]

theorem Instance.approximation (I : Instance V E G) {T : Finset E} (h : I.solve = some T) :
    I.feasible T ∧ ∀ S, I.feasible S →
      (I.value T:ℝ) ≤ approxConstant * logFactor (Fintype.card V) * logFactor (Fintype.card G) *
        (I.value S:ℝ) := by
  obtain ⟨ht,hc⟩ := I.exact_result h
  refine ⟨ht,?_⟩
  intro S hs
  have hn : 0 ≤ I.value S := sum_nonneg fun e _ => I.nonneg e
  exact le_trans (by exact_mod_cast hc S hs)
    (mul_le_mul_of_nonneg_right I.integral.rounds_log (Rat.cast_nonneg.mpr hn))

end GroupSteiner
