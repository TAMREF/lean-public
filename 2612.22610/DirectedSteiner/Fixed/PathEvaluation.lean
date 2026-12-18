import DirectedSteiner.Fixed.Split
import DirectedSteiner.Fixed.Filtered

/-! Interpolation at split paths, including a common pole-clearing factor. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Split
open Hermitian

variable {K A : Type} [Field K] [Fintype K] [CommRing A] [Algebra K A] {d q m : ℕ}

set_option maxHeartbeats 5000000

private theorem interpolate_regular (places : Fin m ↪ paths q K d) (X : Fin (d+1) → A)
    (E : A →ₐ[K] Vec K m) (he : ∀ i j, E (X i) j = (places j).val i)
    (U : Subalgebra K A) (a : A) (ha : ∀ j, E a j ≠ 0) (ha' : a ∈ U)
    (hX : ∀ i, a * X i ∈ U) (y : Vec K m) :
    ∃ x ∈ U, E x = y := by
  let test (j : Fin m) (i : Fin (d+1)) :=
    1 - (a * X i - (places j).val i • a) ^ (Fintype.card K - 1)
  let delta (j : Fin m) := ∏ i, test j i
  have hδ (j : Fin m) : delta j ∈ U := by
    apply U.prod_mem
    intro i _
    exact U.sub_mem U.one_mem (U.pow_mem (U.sub_mem (hX i) (U.smul_mem ha' _)) _)
  have htest (j k : Fin m) (i : Fin (d+1)) :
      E (test j i) k = if (places k).val i = (places j).val i then 1 else 0 := by
    simp only [test,map_sub,map_one,map_pow,map_mul,map_smul,Pi.sub_apply,Pi.pow_apply,
      Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,he]
    rw [mul_comm ((places j).val i),← mul_sub]
    split
    · rename_i heq
      have h : 1 < Fintype.card K := Fintype.one_lt_card
      rw [heq,sub_self,mul_zero,zero_pow (by omega : Fintype.card K-1 ≠ 0),sub_zero]
    · rename_i hne
      rw [FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero (ha _) (sub_ne_zero.mpr hne)),sub_self]
  have hd (j k : Fin m) : E (delta j) k = if k = j then 1 else 0 := by
    unfold delta
    rw [map_prod,Finset.prod_apply]
    by_cases h : k = j
    · subst k
      simp [htest]
    · have hn : ¬∀ i, (places k).val i = (places j).val i :=
        fun heq => h (places.injective (Subtype.ext (funext heq)))
      obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ i) (by rw [htest,ite_eq_right hi])
  refine ⟨∑ j, y j • delta j,U.sum_mem (fun j _ => U.smul_mem (hδ j) _),?_⟩
  funext k
  simp [map_sum,Finset.sum_apply,hd]

theorem interpolate (places : Fin m ↪ paths q K d) (X : Fin (d+1) → A)
    (E : A →ₐ[K] Vec K m) (he : ∀ i j, E (X i) j = (places j).val i) :
    Function.Surjective E := by
  intro y
  obtain ⟨x,_,hx⟩ := interpolate_regular places X E he ⊤ 1 (by simp) (by simp) (by simp) y
  exact ⟨x,hx⟩

theorem reaches (places : Fin m ↪ paths q K d) (X : Fin (d+1) → A)
    (E : A →ₐ[K] Vec K m) (he : ∀ i j, E (X i) j = (places j).val i)
    (F : ℕ → Submodule K A) (hne : ∃ u, (1:A) ∈ F u) (hm : Monotone F)
    (hprod : ∀ {u v} {x y : A}, x ∈ F u → y ∈ F v → x*y ∈ F (u+v))
    (hY : ∃ a : A, (∀ j, E a j ≠ 0) ∧ (∃ u, a ∈ F u) ∧ ∀ i, ∃ u, a * X i ∈ F u) :
    ∃ u, ∀ y, ∃ x ∈ F u, E x = y := by
  let U : Subalgebra K A := {
    carrier := {x | ∃ u, x ∈ F u}
    zero_mem' := ⟨0,Submodule.zero_mem _⟩
    one_mem' := hne
    add_mem' := by
      rintro x y ⟨u,hx⟩ ⟨v,hy⟩
      exact ⟨max u v,(F _).add_mem (hm (le_max_left ..) hx) (hm (le_max_right ..) hy)⟩
    mul_mem' := by
      rintro x y ⟨u,hx⟩ ⟨v,hy⟩
      exact ⟨u+v,hprod hx hy⟩
    algebraMap_mem' := by
      intro r
      obtain ⟨u,hu⟩ := hne
      exact ⟨u,by simpa only [Algebra.smul_def,mul_one] using (F u).smul_mem r hu⟩ }
  obtain ⟨a,ha,ha',hX⟩ := hY
  choose x hx heval using interpolate_regular places X E he U a ha ha' hX
  choose u hu using (show ∀ y, ∃ u, x y ∈ F u from hx)
  exact ⟨univ.sup u,fun y => ⟨x y,hm (le_sup (f:=u) (mem_univ y)) (hu y),heval y⟩⟩

end DirectedSteiner.Fixed.Split
