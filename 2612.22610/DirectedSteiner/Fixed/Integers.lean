import DirectedSteiner.Fixed.Carries
import Mathlib.Data.Fintype.Pi

/-! Appendix C. Convert signed, bounded lists to a family of vector
zero-sum instances. Each vector uses one list entry and the public carry
guess. The first list absorbs the target. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Integer

variable {p b m q : ℕ} {V : Fin p → Type}

def vector (b q : ℕ) (hp : 0 < p) (t : ℕ) (a : Trial p m)
    (i : Fin p) (x : ℕ) (j : Fin m) : ZMod q :=
  (digit b x j : ZMod q) + if i = ⟨0,hp⟩ then
    (value a j : ZMod q) - (digit b t j + b * value a (j.val + 1) : ℕ) else 0

private theorem vector_iff (hp : 0 < p) (hb : 0 < b) (hq : 4*p*b < q)
    (y : Fin p → ℕ) (u : ℕ) (a : Trial p m) :
    equations y u b a ↔ (∑ i, vector b q hp u a i (y i)) = 0 := by
  rw [field_iff y u hp hb hq,funext_iff]
  simp only [vector,Finset.sum_apply,Pi.zero_apply,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
    ← add_sub_assoc,sub_eq_zero,col,Nat.cast_add,Nat.cast_sum]

theorem integer_lists (hp : 0 < p) (hb : 0 < b) (hq : 4*p*b < q)
    (M : ℕ) (hm : 2*p*M < b^m) (x : ∀ i, V i → ℤ) (t : ℤ)
    (hx : ∀ i v, |x i v| ≤ (M:ℤ)) (ht : |t| ≤ (p:ℤ)*M) (v : ∀ i, V i) :
    (∑ i, x i (v i)) = t ↔
      ∃ a : Trial p m, (∑ i, vector b q hp (t + (p:ℤ)*M).toNat a i
        (x i (v i) + M).toNat) = 0 := by
  let y (i : Fin p) := (x i (v i) + M).toNat
  let u := (t + (p:ℤ)*M).toNat
  have hy (i : Fin p) : (y i : ℤ) = x i (v i) + M := by
    apply Int.toNat_of_nonneg
    have := (abs_le.mp (hx i (v i))).1
    omega
  have hu : (u : ℤ) = t + (p:ℤ)*M := by
    apply Int.toNat_of_nonneg
    have := (abs_le.mp ht).1
    omega
  have shift : (∑ i, x i (v i)) = t ↔ (∑ i, y i) = u := by
    rw [← Int.natCast_inj,Nat.cast_sum,hu]
    simp only [hy,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      add_right_cancel_iff]
  rw [mul_assoc] at hm
  have hpm : (p:ℤ)*M = ↑(p*M) := (Nat.cast_mul p M).symm
  have hy' (i : Fin p) : y i < b^m := by
    have := (abs_le.mp (hx i (v i))).2
    have := hy i
    have := Nat.le_mul_of_pos_left M hp
    omega
  have hu' : u < b^m := by
    have := (abs_le.mp ht).2
    omega
  rw [shift,carry_iff y u hp hb hy' hu']
  exact exists_congr (vector_iff hp hb hq y u)

theorem trial_bound {N : ℕ} (hp : 2 ≤ p) (hN : 2 ≤ N)
    (hn : (2*p+1)^3 ≤ N^p) :
    let m := Nat.clog (p^40) (2*p*N^p + 1)
    2*p*N^p < (p^40)^m ∧ Fintype.card (Trial p m)^30 ≤ N^p := by
  intro m
  have hb : 1 < p^40 := Nat.one_lt_pow (by decide) hp
  have hx : 1 < 2*p*N^p + 1 := Nat.lt_add_of_pos_left (by positivity)
  refine ⟨Nat.le_pow_clog hb _,?_⟩
  have hc : (p^40)^(m-1) ≤ 2*p*N^p :=
    Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self (p^40) hx)
  simp only [Trial,Fintype.card_fun,Fintype.card_fin]
  apply (Nat.pow_le_pow_iff_left (n:=4) (by decide)).mp
  calc
    _ = ((p^40)^(m-1))^3 := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ (2*p*N^p)^3 := Nat.pow_le_pow_left hc _
    _ = (2*p)^3 * (N^p)^3 := mul_pow _ _ _
    _ ≤ N^p * (N^p)^3 :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ _) 3).trans hn)
    _ = (N^p)^4 := (pow_succ' _ _).symm

end DirectedSteiner.Fixed.Integer
