import DirectedSteiner.Clique.Matrix
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity

/-! Appendix A.1. Compute both prime-power tests directly in Z/6Z.
Multiplication by 3 kills even coefficients and by 4 kills multiples
of three. Vandermonde's identity supplies the separated coefficients. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


abbrev R := ZMod 6

variable {p a P k : ℕ} {r : R}

theorem periodic (hp : p.Prime) (hr : r*p = 0) (hk : k < p^a) (n : ℕ) :
    r*((n+p^a).choose k:R) = r*(n.choose k:R) := by
  rw [Nat.add_comm,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.cast_sum,mul_sum]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro i hi hne
    have h : i < p^a := lt_of_le_of_lt (mem_range_succ_iff.mp hi) hk
    obtain ⟨m,hm⟩ := hp.dvd_choose_pow hne h.ne
    dsimp
    rw [hm,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← mul_assoc,hr,zero_mul,zero_mul]

theorem shifted (hp : p.Prime) (hr : r*p = 0) (hk : k < p^a) (n q : ℕ) :
    r*((n+p^a*q).choose k:R) = r*(n.choose k:R) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,← add_assoc,periodic hp hr hk,ih]

theorem detect (hp : p.Prime) (hr : r*p = 0) (hP : P = p^a) (z : ℕ) :
    r - r * ((z+(P-1)).choose (P-1):R) = if P ∣ z then 0 else r := by
  subst P
  have h : 0 < p^a := pow_pos hp.pos _
  have hk : p^a-1 < p^a := by omega
  split
  · rename_i hd
    obtain ⟨m,rfl⟩ := hd
    rw [add_comm,shifted hp hr hk,Nat.choose_self,Nat.cast_one,mul_one,sub_self]
  · rename_i hd
    have hn : z%p^a ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
    have hl := Nat.mod_lt z h
    have he : z+(p^a-1) = (z%p^a-1) + p^a*(z/p^a+1) := by
      rw [Nat.mul_add,mul_one]
      have := Nat.mod_add_div z (p^a)
      omega
    rw [he,shifted hp hr hk,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero,sub_zero]

def coefficient (P : ℕ) (r : R) (j : ℕ) :=
  (if j = 0 then r else 0) - r * ((P-1).choose (P-1-j) : R)

theorem combination (hP : 0 < P) (r : R) (z : ℕ) :
    ∑ j ∈ range P, coefficient P r j * (z.choose j:R) =
    r - r * ((z+(P-1)).choose (P-1):R) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (P-1).succ = P by omega,Nat.cast_sum,mul_sum]
  unfold coefficient
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_range,ite_eq_left hP,
    Nat.choose_zero_right,Nat.cast_one,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  ring

end DirectedSteiner.Encoding
