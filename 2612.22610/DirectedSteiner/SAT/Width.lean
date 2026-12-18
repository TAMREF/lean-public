import DirectedSteiner.SAT.Design

/-! One integer envelope for the dimension, the field bit length, the
restriction degree, and the encoding length. It depends only on s. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


def smallLog (s : ℕ) := Nat.clog 2 (bits s)
def exponent (s : ℕ) := vars s ^ 2 * smallLog s
def width (s : ℕ) := 2^(256*exponent s)
def overhead (s : ℕ) := width s ^ 10

variable {s : ℕ}

theorem smallLog_pos (hs : 0 < s) : 0 < smallLog s :=
  Nat.clog_pos (by decide) (bits_lower hs)

theorem exp_pos (hs : 0 < s) : 0 < exponent s :=
  Nat.mul_pos (pow_pos (vars_pos _) _) (smallLog_pos hs)

theorem width_large (hs : 0 < s) : 256 ≤ width s :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ 256*exponent s by have := exp_pos hs; omega)

theorem vars_bits (hs : 0 < s) : vars s ≤ bits s := by
  have hl := bits_lower hs
  exact Nat.find_min' (enough (bits s) 3 (by decide))
    ⟨by omega,Nat.le_self_pow (by decide) _⟩

theorem bits_exp (s : ℕ) : bits s ≤ 2^exponent s :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (pow_pos (vars_pos s) 2)))

theorem bits_width (s : ℕ) : bits s ≤ width s :=
  (bits_exp _).trans (Nat.pow_le_pow_right (by decide) (by omega : exponent s ≤ 256*exponent s))

theorem degree_width (hs : 0 < s) : degree s ≤ width s := by
  have h : vars s^2 ≤ exponent s := Nat.le_mul_of_pos_right _ (smallLog_pos hs)
  have hr := (radix_upper s).trans (Nat.pow_le_pow_right (by decide) h)
  apply (Nat.mul_le_mul ((vars_bits hs).trans (bits_exp _)) hr).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega : exponent s+exponent s ≤ 256*exponent s)

theorem low_log (hs : 0 < s) : lg (tableSize s) ≤ 2*(vars s:ℝ)*bits s := by
  have hm : (0:ℝ) < tableSize s :=
    Nat.cast_pos.mpr (by have := table_large hs; omega)
  apply (le_two hm).mp
  have he : tableSize s ≤ 2^(2*vars s*bits s) := by
    have hb : bits s ≤ (2^bits s)^vars s :=
      Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (vars_pos s).ne' _)
    unfold tableSize order
    refine (Nat.mul_le_mul_right _ hb).trans_eq ?_
    rw [← pow_mul,← pow_add]; congr 1; ring
  rw [show 2*(vars s:ℝ)*bits s = (↑(2*vars s*bits s:ℕ):ℝ) by push_cast; ring,two_nat]
  exact_mod_cast he

theorem high_log (hs : 0 < s) : lg (lg (tableSize s)) ≤ 3*smallLog s := by
  have hm := Encoding.log_input (table_large hs)
  have hx : 2*(vars s:ℝ)*bits s ≤ two (3*smallLog s) := by
    have hb : bits s ≤ 2^smallLog s := Nat.le_pow_clog (by decide) _
    have he : 2*vars s*bits s ≤ 2^(3*smallLog s) := by
      rw [show 3*smallLog s = smallLog s+smallLog s+smallLog s by omega,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((bits_lower hs).trans hb)
        ((vars_bits hs).trans hb)) hb
    rw [show 3*(smallLog s:ℝ) = (↑(3*smallLog s:ℕ):ℝ) by push_cast; ring,two_nat]
    exact_mod_cast he
  exact (le_two (show 0 < lg (tableSize s) by linarith)).mp ((low_log hs).trans hx)

theorem rate_exp (hs : 0 < s) : Encoding.rate (tableSize s) ≤ 3*exponent s := by
  have hm := Encoding.log_input (table_large hs)
  have hl := Encoding.log_one hm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  apply (mul_le_mul (low_log hs) (high_log hs) (by linarith) (by positivity)).trans
  have hb := cube s
  have hp := smallLog_pos hs
  have he : 2*vars s*bits s*(3*smallLog s) ≤ (3*exponent s)^2 := by
    calc
      _ ≤ 2*vars s*(vars s^3)*(3*smallLog s^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hb)
          (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
      _ = 6*exponent s^2 := by unfold exponent; ring
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  exact_mod_cast he

theorem length_width {U : ℕ} (B : Design s U) (hs : 0 < s) :
    Encoding.length B.T ≤ width s := by
  have he : (Encoding.length B.T:ℝ) ≤ two (↑(256*exponent s:ℕ)) := by
    apply (B.length_bound hs).trans
    apply two_mono.monotone
    push_cast
    linarith [rate_exp hs, Nat.cast_nonneg (α:=ℝ) (exponent s)]
  rw [two_nat] at he
  unfold width
  exact_mod_cast he

end DirectedSteiner.SAT
