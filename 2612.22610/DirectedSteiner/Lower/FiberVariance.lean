import DirectedSteiner.Lower.HashPair

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem parity_sq (S : Finset (Fin b)) (x : Cube b) : parity S x ^ 2 = 1 := by
  rw [parity,← prod_pow]
  apply prod_eq_one
  intros
  split <;> norm_num

private theorem vanish {i j : Finset (Fin b)} {a : Fin b} (hi : a ∈ i) (hj : a ∉ j) :
    (∑ x : Cube b, parity i x * parity j x) = 0 := by
  let flip (x : Cube b) : Cube b := Function.update x a (!x a)
  have inv : Function.Involutive flip := by
    intro x
    funext t
    by_cases ht : t = a <;> simp [flip,ht]
  have keep (S : Finset (Fin b)) (hs : a ∉ S) (x : Cube b) :
      parity S (flip x) = parity S x := by
    apply prod_congr rfl
    intro t ht
    have hn : t ≠ a := by rintro rfl; exact hs ht
    simp [flip,hn]
  have rev (x : Cube b) : parity i (flip x) = -parity i x := by
    have h := keep (i.erase a) (notMem_erase _ _) x
    unfold parity at *
    rw [← mul_prod_erase i _ hi, h, ← mul_prod_erase i (fun t => if x t then (-1:ℤ) else 1) hi]
    simp [flip]
    cases x a <;> simp
  have he := Equiv.sum_comp inv.toPerm (fun x => parity i x * parity j x)
  change (∑ x, parity i (flip x) * parity j (flip x)) = _ at he
  simp_rw [rev,keep _ hj,neg_mul,sum_neg_distrib] at he
  omega

private theorem moment [NeZero m] (x y : Cube b) (r : ZMod m) :
    (∑ w : Key b m,
      ((if hash w x = r then (1:ℤ) else 0) * m - 1) *
      ((if hash w y = r then (1:ℤ) else 0) * m - 1)) =
    if x = y then (Fintype.card (Key b m):ℤ) * (m-1:ℤ) else 0 := by
  have eq (w : Key b m) :
      ((if hash w x = r then (1:ℤ) else 0) * m - 1) *
      ((if hash w y = r then (1:ℤ) else 0) * m - 1) =
      (if hash w x = r ∧ hash w y = r then (1:ℤ) else 0)*m^2 -
        (if hash w x = r then (1:ℤ) else 0)*m -
        (if hash w y = r then (1:ℤ) else 0)*m + 1 := by
    by_cases hx : hash w x = r <;> by_cases hy : hash w y = r <;> simp [hx,hy] <;> ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,hash_single,sum_const,
    card_univ,nsmul_eq_mul,mul_one]
  by_cases h : x = y
  · subst y
    simp only [and_self,ite_true,sq,← mul_assoc,hash_single]
    ring
  · rw [ite_eq_right h,hash_pair h]
    ring

theorem parity_orthogonal (i j : Finset (Fin b)) :
    (∑ x : Cube b, parity i x * parity j x) = if i = j then (2:ℤ)^b else 0 := by
  split
  · rename_i h
    subst j
    simp only [← sq,parity_sq,sum_const,card_univ,nsmul_eq_mul,mul_one]
    simp [Cube]
  · rename_i h
    by_cases hi : i ⊆ j
    · obtain ⟨a,ha,hb⟩ := not_subset.mp (show ¬j ⊆ i from fun t => h (Subset.antisymm hi t))
      simp_rw [mul_comm (parity i _)]
      exact vanish ha hb
    · obtain ⟨a,ha,hb⟩ := not_subset.mp hi
      exact vanish ha hb

theorem fiber_variance [NeZero m] (b d : ℕ) :
    ∑ w : Key b m, error d w =
    (Fintype.card (Key b m) : ℤ) * m * (m - 1 : ℤ) * (Fintype.card (Low b d) : ℤ)^2 * 2^b := by
  let Z := fun (r : ZMod m) (x : Cube b) (w : Key b m) =>
    ((if hash w x = r then (1:ℤ) else 0) * m - 1)
  have row (r : ZMod m) (i j : Low b d) :
      (∑ w : Key b m, ((m:ℤ)*gram d w r i j - if i = j then (2:ℤ)^b else 0)^2) =
      (2:ℤ)^b * ((Fintype.card (Key b m) : ℤ) * (m-1:ℤ)) := by
    let f (x : Cube b) := parity i.val x * parity j.val x
    have dec (w : Key b m) :
        (m:ℤ)*gram d w r i j - (if i = j then (2:ℤ)^b else 0) = ∑ x, f x * Z r x w := by
      have he := parity_orthogonal i.val j.val
      simp only [Subtype.val_inj] at he
      rw [← he,gram,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold f Z
      split <;> ring
    simp_rw [dec,sq,sum_mul_sum]
    rw [sum_comm]
    have term (x : Cube b) :
        (∑ w, ∑ y, f x * Z r x w * (f y * Z r y w)) =
          (Fintype.card (Key b m) : ℤ) * (m-1:ℤ) := by
      rw [sum_comm]
      simp_rw [show ∀ y w, f x * Z r x w * (f y * Z r y w) =
        f x * f y * (Z r x w * Z r y w) from fun _ _ => by ring, ← mul_sum]
      simp only [Z,moment,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
      unfold f
      rw [← sq,mul_pow,parity_sq,parity_sq,one_mul,one_mul]
    simp_rw [term]
    simp [Cube]
  unfold error
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ (α:=Key b m)) (t:=univ (α:=Low b d)),row]
  simp only [sum_const,card_univ,nsmul_eq_mul,ZMod.card]
  ring

end DirectedSteiner.Fixed.Odd.Construction
