import DirectedSteiner.Lower.FiberCarry
import Mathlib.Data.Fintype.Perm

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def Slice (t : ℕ) (a : Cube b → ZMod p) :=
  (∑ y, a y) = 1 ∧
  (∀ y, weight y ≠ t → a y = 0) ∧
  (∀ (y : Cube b) (e : Equiv.Perm (Fin b)), a (y ∘ e) = a y)

private theorem factorial_unit [Fact p.Prime] (hp : b < p) :
    b.factorial.Coprime p := by
  have hprime : Nat.Prime p := Fact.out
  apply Nat.Coprime.symm
  rw [hprime.coprime_iff_not_dvd]
  induction b with
  | zero => exact hprime.not_dvd_one
  | succ b ih =>
    rw [Nat.factorial_succ,hprime.dvd_mul]
    exact not_or.mpr ⟨fun h => hp.not_ge (Nat.le_of_dvd (Nat.succ_pos b) h),
      ih (by omega)⟩

private theorem weight_perm (x : Cube b) (e : Equiv.Perm (Fin b)) :
    weight (x ∘ e) = weight x := by
  rw [weight,weight,card_filter,card_filter]
  exact Equiv.sum_comp e (fun i => if x i then 1 else 0)

theorem slice_exists [Fact p.Prime] (hp : b < p) (t : ℕ) (ht : t ≤ b) :
    ∃ a : Cube b → ZMod p, Slice t a := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin b)).card by simpa using ht)
  let x : Cube b := fun i => decide (i ∈ S)
  have hx : weight x = t := by
    have he : (univ.filter fun i => x i) = S := by ext; simp [x]
    exact (congrArg Finset.card he).trans hS
  let u := (b.factorial : ZMod p)⁻¹
  let a (y : Cube b) := ∑ e : Equiv.Perm (Fin b), if y = x ∘ e then u else 0
  refine ⟨a,?_,?_,?_⟩
  · unfold a
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_perm,Fintype.card_fin]
    exact ZMod.coe_mul_inv_eq_one _ (factorial_unit hp)
  · intro y hy
    apply sum_eq_zero
    intro e _
    apply ite_eq_right
    intro h
    exact hy ((congrArg weight h).trans ((weight_perm x e).trans hx))
  · intro y e
    unfold a
    rw [← Equiv.sum_comp (Equiv.mulRight e)
      (fun f => if y ∘ e = x ∘ f then u else 0)]
    apply sum_congr rfl
    intro f _
    change (if y ∘ e = (x ∘ f) ∘ e then u else 0) = _
    have he : y ∘ e = (x ∘ f) ∘ e ↔ y = x ∘ f := e.surjective.injective_comp_right.eq_iff
    simp only [he]

end DirectedSteiner.Fixed.Odd.Construction
