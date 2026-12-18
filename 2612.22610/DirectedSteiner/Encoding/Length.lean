import DirectedSteiner.Encoding.Projection
import DirectedSteiner.Encoding.Dimension

/-! The full universe includes an address, a side bit, and the stored
answer. The number of bits, rather than the number of possible codes,
is subpolynomial in the length of the word. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


variable (D : Type) [Fintype D] [DecidableEq D]

theorem addresses : Fintype.card (Address D) = 6^Fintype.card D := by
  rw [Fintype.card_fun,ZMod.card]

theorem field_size : Fintype.card F4 = 4 := by
  rw [Fintype.card_prod,ZMod.card]

theorem universe_size : Fintype.card (Code D) = 8 * 24^Fintype.card D := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,addresses,
    Fintype.card_prod,Fintype.card_fun,field_size,show 24 = 6*4 by rfl,mul_pow 6 4]
  ring

def length (D : Type) [Fintype D] [DecidableEq D] := Nat.clog 2 (Fintype.card (Code D))

theorem bit_size : length D ≤ 5 * Fintype.card D + 3 := by
  apply Nat.clog_le_of_le_pow
  rw [universe_size,pow_add,pow_mul,mul_comm _ (2^3)]
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide) _)

variable {M : ℕ}

theorem rate_one (hM : 4 ≤ M) : 1 ≤ rate M := by
  have h := log_input hM
  have hh := log_one h
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem length_bound (hM : 4 ≤ M) :
    (length (Dimensions M):ℝ) ≤ two (79*rate M) := by
  have ht := rate_one hM
  have hu : 1 ≤ two (76*rate M) :=
    two_zero.symm.trans_le (two_mono.monotone (by linarith))
  have h₀ : (length (Dimensions M):ℝ) ≤ 5*Fintype.card (Dimensions M)+3 :=
    by exact_mod_cast bit_size (Dimensions M)
  calc
    _ ≤ 8 * two (76*rate M) := by linarith only [dimension_bound hM,hu,h₀]
    _ = two (3+76*rate M) := by
      have he : two 3 = 8 := by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,two_nat]
        norm_num
      rw [two_add,he]
    _ ≤ _ := two_mono.monotone (by linarith)

theorem work (hM : 4 ≤ M) :
    M * (Fintype.card (Dimensions M) + 1) ≤ M^77 + M := by
  rw [mul_add,mul_one,pow_succ' M 76]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (enumerable hM)) _

end DirectedSteiner.Encoding
