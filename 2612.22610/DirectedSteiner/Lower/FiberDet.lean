import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import DirectedSteiner.Lower.FiberSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable [NeZero m]

private theorem kernel_error {U : Type} [Fintype U] [DecidableEq U] (M : Matrix U U ℤ)
    (c t : ℤ) (h : M.det = 0) :
    t^2 ≤ ∑ i, ∑ j, (c * M i j - if i = j then t else 0)^2 := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hnorm : 0 < ∑ i, v i ^ 2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  let E (i j : U) := c * M i j - if i = j then t else 0
  have hrow (i : U) : (∑ j, E i j * v j) = -(t * v i) := by
    have hz : (∑ j, M i j * v j) = 0 := congrFun he i
    simp only [E,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hz,mul_zero,zero_sub]
    simp [ite_mul]
  apply le_of_mul_le_mul_right _ hnorm
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  have cs := sum_mul_sq_le_sq_mul_sq univ (E i) v
  rw [hrow,neg_sq,mul_pow] at cs
  exact cs

private theorem parity_abs (S : Finset (Fin b)) (x : Cube b) :
    (parity S x).natAbs = 1 := by
  rw [parity,Int.natAbs_prod]
  apply prod_eq_one
  intro i _
  split <;> norm_num

private theorem entry_bound (w : Key b m) (r : ZMod m) (i j : Low b d) :
    (gram d w r i j).natAbs ≤ 2^b := by
  calc
    _ ≤ ∑ s : ZMod m, (gram d w s i j).natAbs :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)
    _ ≤ ∑ s : ZMod m, ∑ x : Cube b,
        (if hash w x = s then parity i.val x * parity j.val x else 0).natAbs :=
      sum_le_sum (fun _ _ => Int.natAbs_sum_le _ _)
    _ = _ := by
      rw [sum_comm]
      simp [apply_ite Int.natAbs,Int.natAbs_mul,parity_abs,Cube]

private theorem det_by_entries {U : Type} [Fintype U] [DecidableEq U] (M : Matrix U U ℤ)
    (a : ℕ) (h : ∀ i j, (M i j).natAbs ≤ a) :
    M.det.natAbs ≤ (Fintype.card U).factorial * a^(Fintype.card U) := by
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm U, ∏ _i : U, a := by
      apply sum_le_sum
      intro σ _
      rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul,Int.natAbs_prod]
      exact prod_le_prod (fun i _ => h (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

theorem det_nonzero {w : Key b m} (h : error d w < (2:ℤ)^(2*b)) (r : ZMod m) :
    (gram d w r).det ≠ 0 := by
  intro hz
  apply h.not_ge
  rw [mul_comm 2 b,pow_mul]
  apply (kernel_error (gram d w r) m ((2:ℤ)^b) hz).trans
  unfold error
  refine single_le_sum (f:=fun s : ZMod m => ∑ i : Low b d, ∑ j : Low b d,
    ((m:ℤ)*gram d w s i j - if i = j then (2:ℤ)^b else 0)^2) ?_ (mem_univ r)
  intro s _
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem det_upper (w : Key b m) (r : ZMod m) (d : ℕ) :
    (gram d w r).det.natAbs ≤ 2^((b+1)*2 * 2^b) := by
  let H := Fintype.card (Low b d)
  have hh : H ≤ 2^b := by
    simpa using Fintype.card_subtype_le (fun S : Finset (Fin b) => S.card ≤ d)
  apply (det_by_entries (gram d w r) (2^b) (entry_bound w r)).trans
  calc
    H.factorial * (2^b)^H ≤ (2^b)^H * (2^b)^H :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow H).trans (Nat.pow_le_pow_left hh H))
    _ = 2^(b * 2 * H) := by
      rw [← pow_add,← pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) hh)

end DirectedSteiner.Fixed.Odd.Construction
