import GroupSteiner.CompressedTour.Layout

/-! The counter at every vertex is a cumulative allocation in child units. -/

namespace GroupSteiner.Tour.Layout
open Search

variable (C : Layout) {h : ℕ}

def cap := 32*C.D^2
def limit := C.P.q*C.cap

theorem key_size (hh : C.P.p ≤ h) :
    (C.P.q+3)*(2^h+2)*(C.limit+1) ≤ 2^(7*h+8) := by
  have hq : C.P.q ≤ 2^h := Nat.pow_le_pow_right (by decide) hh
  have hq' := C.P.q_ge
  have h₁ : C.P.q+3 ≤ 2^(h+1) := by rw [pow_succ]; omega
  have h₂ : 2^h+2 ≤ 2^(h+1) := by rw [pow_succ]; omega
  have h₃ : C.limit+1 ≤ 2^(5*h+6) := by
    have hD : C.D ≤ 2^(2*h) := C.depth.trans (C.P.b_pow.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
    have hc : C.limit ≤ 2^(5*h+5) := by
      calc
        _ ≤ 2^h*(2^5*(2^(2*h))^2) :=
          Nat.mul_le_mul hq (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hD _))
        _ = _ := by
          rw [← pow_mul,← pow_add,← pow_add]
          congr 1
          omega
    have := Nat.lt_two_pow_self (n:=5*h+5)
    rw [show 5*h+6=5*h+5+1 by omega,pow_succ]
    omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem double_square {N : ℕ} (hh : C.P.p ≤ h) (hn : N ≤ 2^(7*h+8)) :
    2*N^2 ≤ 2^(32*h) := by
  have := C.P.hp
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2)).trans
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GroupSteiner.Tour.Layout
