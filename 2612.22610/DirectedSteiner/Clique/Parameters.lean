import DirectedSteiner.Clique.Laws

/-! Exact parameters and rounding in Section 9. The block count is
the integer ceiling of 16 L / d₀². -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


def bits (N : ℕ) := Nat.clog 2 N
def blocks (N q : ℕ) := (16*bits N + side q^2 - 1) / side q^2
def width (N q : ℕ) := blocks N q * side q^2
def words (N q : ℕ) := 2^width N q

structure Large (N q : ℕ) : Prop where
  min : 3 ≤ q
  fit : q ≤ N
  enough : side q^2 ≤ bits N

variable {N q : ℕ}

theorem side_bound (hq : 3 ≤ q) : side q ≤ 32*q^6 := by
  have hh : 2*height q ≤ q^2 := (twice q).trans_le
    (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  calc
    _ = 8*(2*height q)^2 * q * (q+5) := by unfold side repeats; ring
    _ ≤ 8*(q^2)^2 * q * (4*q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)))
        (by omega)
    _ = _ := by ring

theorem q_side (hq : 3 ≤ q) : q ≤ side q := by
  have h := height_pos hq
  calc
    _ ≤ 32*height q*q := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ repeats q := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ h

theorem h_side (hq : 3 ≤ q) : height q ≤ side q :=
  Nat.le_mul_of_pos_right _ (repeats_pos hq)

theorem ceil_bits (hN : 1 < N) : 2 ^ bits N ≤ 2*N := by
  have hp : 0 < bits N := Nat.clog_pos (by decide) hN
  have he : 2 ^ (bits N).pred < N := Nat.pow_pred_clog_lt_self 2 hN
  calc
    _ = 2 * 2 ^ (bits N).pred := by rw [← pow_succ',show (bits N).pred+1 = bits N from Nat.succ_pred_eq_of_pos hp]
    _ ≤ _ := Nat.mul_le_mul_left _ he.le

namespace Large
variable (p : Large N q)
include p

theorem input : 3 ≤ N := p.min.trans p.fit

theorem log_pos : 0 < bits N := Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide) p.input)

theorem rounding : 16*bits N ≤ width N q ∧ width N q ≤ 17*bits N := by
  have hp : 0 < side q^2 := pow_pos (side_pos p.min) _
  have ha := Nat.div_mul_le_self (16*bits N + side q^2 - 1) (side q^2)
  have hb := Nat.lt_mul_div_succ (16*bits N + side q^2 - 1) hp
  rw [Nat.mul_add,mul_one,mul_comm (side q^2)] at hb
  have he := p.enough
  unfold width blocks
  omega

theorem nonzero : 0 < blocks N q := by
  have ha := p.rounding.1
  have := p.log_pos
  unfold width at ha
  by_contra! h
  rw [show blocks N q = 0 by omega,zero_mul] at ha
  omega

theorem clwidth : bits N ≤ 64*q^12*blocks N q := by
  have he : side q^2 ≤ 1024*q^12 := (Nat.pow_le_pow_left (side_bound p.min) 2).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
  exact p.rounding.1.trans ((Nat.mul_le_mul_left _ he).trans_eq (by ring))

theorem alphabet : N ≤ words N q :=
  (Nat.le_pow_clog (by decide : 1 < 2) N).trans
    (Nat.pow_le_pow_right (by decide) (by change bits N ≤ _; have := p.rounding.1; omega))

theorem scan_bound : words N q ≤ N^34 := by
  have hn := p.input
  calc
    _ ≤ 2^(17*bits N) := Nat.pow_le_pow_right (by decide) p.rounding.2
    _ = (2^bits N)^17 := by rw [mul_comm,pow_mul]
    _ ≤ (N^2)^17 := Nat.pow_le_pow_left ((ceil_bits (by omega : 1 < N)).trans
      (by rw [sq]; exact Nat.mul_le_mul_right N (by omega))) _
    _ = _ := (pow_mul ..).symm

theorem height_bound : height q + 1 ≤ words N q := by
  have hc := h_side p.min
  have hw : side q^2 ≤ width N q := Nat.le_mul_of_pos_left _ p.nonzero
  exact (Nat.succ_le_succ (hc.trans ((Nat.le_self_pow (by decide) _).trans hw))).trans
    (Nat.lt_two_pow_self)

end Large

def labeling (N q : ℕ) : Label N (blocks N q) (side q) :=
  Names.greedy (Fin (blocks N q) × Entry (side q)) N

theorem separated (p : Large N q) : Separated (labeling N q) := by
  have he : Fintype.card (Fin (blocks N q) × Entry (side q)) = width N q := by
    rw [Fintype.card_prod,Fintype.card_fin,entries,width,sq]
  intro i j hij
  have h := Names.separated (I:=Fin (blocks N q) × Entry (side q)) (L:=bits N)
    (by rw [he]; exact p.rounding.1) (Nat.le_pow_clog (by decide) N) i j hij
  rw [he,width,sq] at h
  exact h

end DirectedSteiner.Clique
