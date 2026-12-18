import DirectedSteiner.Lower.CubeMoment

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem parity_toggle (S : Finset (Fin b)) (i : Fin b) (x : Cube b) :
    (parity (toggle S i) x : ZMod p) =
      (if x i then -1 else 1) * (parity S x : ZMod p) := by
  have h : parity (toggle S i) x = (if x i then -1 else 1) * parity S x := by
    unfold toggle parity
    split
    · rename_i hi
      rw [← mul_prod_erase S _ hi,← mul_assoc]
      split <;> simp
    · rename_i hi
      rw [prod_insert hi]
  rw [h,Int.cast_mul,Int.cast_ite,Int.cast_neg,Int.cast_one]

private theorem insert_swap {a : Joint b p}
    (hs : ∀ x y (e : Equiv.Perm (Fin b)), a x (y ∘ e) = a x y)
    (S T : Finset (Fin b)) {i j : Fin b} (hi : i ∉ T) (hj : j ∉ T) :
    moment a S (insert i T) = moment a S (insert j T) := by
  let e := Equiv.swap i j
  let E : Equiv.Perm (Cube b) :=
    ⟨fun y => y ∘ e,fun y => y ∘ e,
      fun y => funext fun k => congrArg y (Equiv.swap_apply_self i j k),
      fun y => funext fun k => congrArg y (Equiv.swap_apply_self i j k)⟩
  refine sum_congr rfl fun x _ => Fintype.sum_equiv E _ _ fun y => ?_
  have ht : parity T (y ∘ e) = parity T y := by
    refine prod_congr rfl fun k hk => ?_
    have he : e k = k := Equiv.swap_apply_of_ne_of_ne
      (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))
    simp [he]
  have hp : parity (insert j T) (E y) = parity (insert i T) y := by
    have he : e j = i := Equiv.swap_apply_right i j
    change parity (insert j T) (y ∘ e) = _
    unfold parity at ht ⊢
    rw [prod_insert hj,prod_insert hi,ht,Function.comp_apply,he]
  rw [hp,show a x (E y) = a x y from hs x y e]

private theorem sum_toggle {a : Joint b p}
    (hs : ∀ x y (e : Equiv.Perm (Fin b)), a x (y ∘ e) = a x y)
    (S T : Finset (Fin b)) (j : Fin b) (hj : j ∉ T) :
    (∑ i, moment a S (toggle T i)) =
      (∑ i ∈ T, moment a S (T.erase i)) +
      ((b:ZMod p) - (T.card:ZMod p)) * moment a S (insert j T) := by
  rw [← sum_add_sum_compl T]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun i hi => by rw [toggle,ite_eq_left hi])) ?_
  calc
    _ = ∑ _ ∈ Tᶜ, moment a S (insert j T) := by
      refine sum_congr rfl fun i hi => ?_
      rw [toggle,ite_eq_right (mem_compl.mp hi)]
      exact insert_swap hs S T (mem_compl.mp hi) hj
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _),
      Fintype.card_fin]

private theorem expand_moments (a : Joint b p) (c : Fin b → ZMod p)
    (S T : Fin b → Finset (Fin b)) :
    (∑ i, c i * moment a (S i) (T i)) =
      ∑ x, ∑ y, ∑ i, c i * (a x y * (parity (S i) x : ZMod p) * (parity (T i) y : ZMod p)) := by
  simp only [moment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem fiber_identity {w : Key b m} {r : ZMod m} {a : Joint b p} (h : Fiber w d r a)
    (S T : Finset (Fin b)) (j : Fin b) (hj : j ∉ T) :
    level (p:=p) w r * moment a S T =
    (∑ i : Fin b, ((w.2 i).val : ZMod p) * moment a (toggle S i) T) -
    (m:ZMod p) * ((∑ i ∈ T, moment a S (T.erase i)) +
      ((b:ZMod p) - (T.card:ZMod p)) * moment a S (insert j T)) := by
  rw [← sum_toggle h.2.1 S T j hj,mul_sum (a:=(m:ZMod p))]
  rw [expand_moments a (fun i => ((w.2 i).val : ZMod p)) (toggle S) (fun _ => T),
    expand_moments a (fun _ => (m:ZMod p)) (fun _ => S) (toggle T)]
  rw [moment,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : linearForm (theta (p:=p) w) (Sum.elim x y) = level w r
  · rw [← he,linearForm,Fintype.sum_sum_type,add_mul,sum_mul,sum_mul,
      sub_eq_add_neg,← sum_neg_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl (fun i _ => ?_)) (sum_congr rfl (fun i _ => ?_))
    · rw [parity_toggle]
      change (w.2 i).val * (if x i then (-1:ZMod p) else 1) *
        (a x y * (parity S x : ZMod p) * (parity T y : ZMod p)) = _
      ring
    · rw [parity_toggle]
      change -(m:ZMod p) * (if y i then (-1:ZMod p) else 1) *
        (a x y * (parity S x : ZMod p) * (parity T y : ZMod p)) = _
      ring
  · simp [h.1 x y he]

end DirectedSteiner.Fixed.Odd.Construction
