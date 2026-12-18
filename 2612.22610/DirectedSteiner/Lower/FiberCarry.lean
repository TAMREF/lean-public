import DirectedSteiner.Lower.FiberWeights

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable [NeZero m]

def subtotal (w : Key b m) (x : Cube b) :=
  w.1.val + ∑ i, if x i then (w.2 i).val else 0

def carry (w : Key b m) (x : Cube b) := subtotal w x / m

def theta (w : Key b m) : Fin b ⊕ Fin b → ZMod p :=
  Sum.elim (fun i => (w.2 i).val) (fun _ => -(m:ZMod p))

def level (w : Key b m) (r : ZMod m) : ZMod p :=
  (∑ i, ((w.2 i).val : ZMod p)) - b*m + 2*((w.1.val:ZMod p) - r.val)

def linearForm {I K : Type} [Fintype I] [CommRing K] (a : I → K) (x : I → Bool) :=
  ∑ i, a i * (if x i then -1 else 1)

def weight (x : Cube b) := (univ.filter fun i => x i).card

private theorem signed_sum (a : Fin b → ZMod p) (x : Cube b) :
    (∑ i, a i * (if x i then -1 else 1)) =
      (∑ i, a i) - 2 * ∑ i, if x i then a i else 0 := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

theorem carry_eq (w : Key b m) (x : Cube b) :
    carry w x ≤ b ∧ subtotal w x = (hash w x).val + m * carry w x := by
  have hm := NeZero.pos m
  have ht : subtotal w x < (b+1)*m := by
    have hsum : (∑ i, if x i then (w.2 i).val else 0) ≤ b*m := by
      apply (sum_le_card_nsmul _ _ m ?_).trans
      · rw [card_univ,Fintype.card_fin,smul_eq_mul]
      · intro i _
        split
        · exact (w.2 i).val_lt.le
        · exact Nat.zero_le _
    unfold subtotal
    rw [add_mul,one_mul]
    have := w.1.val_lt
    omega
  have he : (subtotal w x : ZMod m) = hash w x := by
    simp only [subtotal,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
      ZMod.natCast_zmod_val,hash]
  refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr ht),?_⟩
  rw [← he,ZMod.val_natCast,carry]
  exact (Nat.mod_add_div _ _).symm

theorem level_eq (w : Key b m) (x y : Cube b) (h : weight y = carry w x) :
    linearForm (theta (p:=p) w) (Sum.elim x y) = level w (hash w x) := by
  have hsub := congrArg (fun n : ℕ => (n:ZMod p)) (carry_eq w x).2
  simp only [subtotal,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul] at hsub
  have hx : (∑ i, if x i then ((w.2 i).val : ZMod p) else 0) =
      (hash w x).val + (m : ZMod p) * carry w x - w.1.val := by
    rw [← hsub,add_sub_cancel_left]
  have hy : (∑ i, if y i then -(m:ZMod p) else 0) = (carry w x : ZMod p) * (-m) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← h,weight]
  rw [linearForm,Fintype.sum_sum_type]
  change linearForm (fun i => ((w.2 i).val : ZMod p)) x +
    linearForm (fun _ => -(m:ZMod p)) y = _
  rw [linearForm,linearForm,signed_sum (fun i => ((w.2 i).val : ZMod p)) x,
    signed_sum (fun _ => -(m:ZMod p)) y,hx,hy,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,level]
  ring

theorem level_injective [Fact p.Prime] (w : Key b m) (hp : 2*m < p) :
    Function.Injective (level (p:=p) w) := by
  intro r t he
  unfold level at he
  rw [add_right_inj,mul_sub,mul_sub,sub_right_inj] at he
  have hcast : ((2 * r.val : ℕ) : ZMod p) = ((2 * t.val : ℕ) : ZMod p) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using he
  have hv := congrArg ZMod.val hcast
  have hr := r.val_lt
  have ht := t.val_lt
  rw [ZMod.val_natCast_of_lt (by omega : 2*r.val < p),
    ZMod.val_natCast_of_lt (by omega : 2*t.val < p)] at hv
  exact ZMod.val_injective m (by omega)

end DirectedSteiner.Fixed.Odd.Construction
