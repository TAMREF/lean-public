import DirectedSteiner.SAT.Card
import DirectedSteiner.SAT.Width

/-! Bit counts for states and terminals. Only the ordinary vertex bound
includes the cost of enumerating a block of occurrence assignments. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


def volume (s h U : ℕ) := h*U*width s^7
def extent (s h U : ℕ) := 2^(2*volume s h U + 3*blocks s h)

set_option synthInstance.maxSize 1024
namespace Design

variable {s U h : ℕ} (B : Design s U)

theorem coordinate_bits (hs : 0 < s) :
    Encoding.length B.T * Fintype.card (Rep (degree s) U (bits s)) * h ≤ volume s h U := by
  have hw := width_large hs
  rw [copies]
  calc
    _ ≤ width s * (width s^3 * U * width s * width s^2) * h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (length_width B hs)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
          ((show 8 ≤ width s by omega).trans (Nat.le_self_pow (by decide) _)))
            (degree_width hs)) (Nat.pow_le_pow_left (bits_width _) _)))
    _ = _ := by unfold volume; ring

theorem states (hs : 0 < s) : (Fintype.card B.Z)^h ≤ 2^volume s h U := by
  have hx : Fintype.card (Encoding.Code B.T) ≤ 2^Encoding.length B.T :=
    Nat.le_pow_clog (by decide) _
  rw [Fintype.card_fun,← pow_mul]
  apply (Nat.pow_le_pow_left hx _).trans
  rw [← pow_mul,← mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (B.coordinate_bits hs)

theorem test_bound (hs : 0 < s) (hh : 0 < h) :
    Fintype.card B.C ≤ 2^volume s h U := by
  rw [tests_size,order,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hw := width_large hs
  calc
    _ ≤ width s * (width s * U) := Nat.mul_le_mul (bits_width _)
      (Nat.mul_le_mul_right _ ((vars_bits hs).trans (bits_width _)))
    _ = U*width s^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hh)
      (Nat.pow_le_pow_right (by omega) (by decide))

theorem sinks (hs : 0 < s) (hh : 0 < h) :
    Fintype.card (B.Sinks h) ≤ 2^(2*volume s h U) := by
  rw [Protocol.count_terminals,two_mul (volume s h U),pow_add]
  exact Nat.mul_le_mul (B.test_bound hs hh)
    ((Nat.pow_le_pow_left B.output _).trans (B.states hs))

theorem bounded_sinks (hs : 0 < s) (hh : 0 < h) :
    Fintype.card (B.Sinks h) ≤ extent s h U :=
  (B.sinks hs hh).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

theorem bounded_states (hs : 0 < s) :
    (Fintype.card B.Z)^h ≤ extent s h U :=
  (B.states hs).trans (Nat.pow_le_pow_right (by decide)
    (by omega : volume s h U ≤ 2*volume s h U+3*blocks s h))

include B in
theorem lower_extent (hs : 0 < s) (hh : 0 < h) : 4*s ≤ extent s h U :=
  B.lower.trans ((B.tests_le hs).trans (B.bounded_sinks hs hh))

end Design
end DirectedSteiner.SAT
