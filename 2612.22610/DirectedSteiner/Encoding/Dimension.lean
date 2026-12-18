import DirectedSteiner.Encoding.Size
import DirectedSteiner.Powers

/-! Lemma A.1 with explicit constant 76 in the binary exponent. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


variable {M : ℕ}

def rate (M : ℕ) := Real.sqrt (lg M * lg (lg M))

theorem log_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x :=
  (two_le (show 0 < x by linarith)).mp (by rw [two_one]; exact hx)

theorem log_input (hM : 4 ≤ M) : 2 ≤ lg M := by
  have h : (4:ℝ) ≤ M := by exact_mod_cast hM
  apply (two_le (by linarith : (0:ℝ) < M)).mp
  rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
  linarith

theorem log_power (hM : 4 ≤ M) : base M * lg (base M) ≤ 4 * lg M := by
  have ha : (0:ℝ) < base M := by exact_mod_cast (show 0 < base M by have := base_min M; omega)
  have he : (base M:ℝ)^base M ≤ (M:ℝ)^4 := by exact_mod_cast indices hM
  have hh := log_mono (by positivity) he
  unfold lg at *
  rw [Real.logb_pow,Real.logb_pow] at hh
  norm_num at hh
  exact hh

theorem log_size (hM : 4 ≤ M) : lg (base M) ≤ 3 * lg (lg M) := by
  have ha : (2:ℝ) ≤ base M := by exact_mod_cast base_min M
  have hl := log_input hM
  have ht := log_one hl
  have hx : (base M:ℝ) ≤ 4 * lg M :=
    (le_mul_of_one_le_right (by positivity) (log_one ha)).trans (log_power hM)
  apply (log_mono (by positivity) hx).trans
  have hf : lg 4 = 2 := by
    have h := log_two (1+1)
    rw [two_add,two_one] at h
    norm_num at h
    exact h
  change lg (4 * lg M) ≤ _
  have he : lg (4 * lg M) = lg 4 + lg (lg M) :=
    Real.logb_mul (by norm_num) (by linarith : lg M ≠ 0)
  rw [he,hf]; linarith

theorem exponent_bound (hM : 4 ≤ M) :
    (Nat.sqrt (base M):ℝ) * lg (base M) ≤ 4 * rate M := by
  have ha : (2:ℝ) ≤ base M := by exact_mod_cast base_min M
  have hs : (Nat.sqrt (base M):ℝ)^2 ≤ base M := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le _
  have hl := log_input hM
  have hlog := log_one ha
  have ht := log_one hl
  have h : ((Nat.sqrt (base M):ℝ) * lg (base M) / 4)^2 ≤ lg M*lg (lg M) := by
    have hn := mul_le_mul_of_nonneg_right hs (sq_nonneg (lg (base M)))
    have hm := mul_le_mul (log_power hM) (log_size hM) (by linarith) (by linarith)
    nlinarith only [hn,hm,show 0 ≤ lg M * lg (lg M) by positivity]
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mp (Real.le_sqrt_of_sq_le h)

theorem dimension_bound (hM : 4 ≤ M) :
    (Fintype.card (Dimensions M):ℝ) ≤ two (76 * rate M) := by
  have ha : (2:ℝ) ≤ base M := by exact_mod_cast base_min M
  let l := 19*Nat.sqrt (base M)
  have hl : (Fintype.card (Dimensions M):ℝ) ≤ (base M:ℝ)^l :=
    by exact_mod_cast (dimension (base_min M))
  apply hl.trans
  calc
    _ = two (lg (base M)*l) := by rw [← two_pow,two_log (by linarith : (0:ℝ) < base M)]
    _ ≤ _ := by
      apply two_mono.monotone
      unfold l
      push_cast
      linarith only [exponent_bound hM]

theorem vectors (hM : 4 ≤ M) :
    Nonempty (Matching M (Dimensions M)) ∧
    (Fintype.card (Dimensions M):ℝ) ≤ two (76*rate M) ∧
    Fintype.card (Dimensions M) ≤ M^76 :=
  ⟨⟨matching M⟩,dimension_bound hM,enumerable hM⟩

end DirectedSteiner.Encoding
