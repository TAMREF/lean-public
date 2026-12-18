import DirectedSteiner.Fixed.BinaryReader

/-! Appendix B. The binary design identity implies the retrieval identity
for the explicitly shifted address and the stored answer table. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Binary.Design

variable {I U T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (s : U → Finset I) (r : T → Finset I)

abbrev Cell {A : Type} (f : A → Finset I) := Σ a, ↥(f a) → Bit
def restrictTo (x : I → Bit) (J : Finset I) := fun i : J => x i
def shift (i : I → Bit) (q : Cell s) : Bit :=
  if q.2 = restrictTo i (s q.1) then 1 else 0
def selectAt (y : Address (Cell s)) (z : I → Bit) (u : U) : Bit :=
  y ⟨u,restrictTo z (s u)⟩
def store (f : T → (U → Bit) → Bit) (x : (I → Bit) → Bit)
    (y : Address (Cell s)) (q : Cell r) : Bit :=
  ∑ z : I → Bit, if restrictTo z (r q.1) = q.2 then x z * f q.1 (selectAt s y z) else 0
def decode (i : I → Bit) (a : Answer (Cell r)) := ∑ t, a ⟨t,restrictTo i (r t)⟩

theorem identity (f : T → (U → Bit) → Bit)
    (hf : ∀ (y : U → Bit) (l : I → Bit),
      (∑ t, (∏ j ∈ r t, l j) * (f t y + f t (y + fun u => ∏ j ∈ s u, l j))) =
      ∏ j, l j)
    (x : (I → Bit) → Bit) (i : I → Bit) (y : Address (Cell s)) :
    decode r i (store s r f x y) + decode r i (store s r f x (y + shift s i)) = x i := by
  simp only [decode,store,← sum_add_distrib]
  rw [sum_comm]
  apply Eq.trans (b:=∑ z, if z = i then x z else 0)
  · refine sum_congr rfl fun z _ => ?_
    let l (j : I) : Bit := if z j = i j then 1 else 0
    have mon (J : Finset I) :
        (∏ j ∈ J, l j) = if restrictTo z J = restrictTo i J then 1 else 0 := by
      split
      · rename_i h
        exact prod_eq_one fun j hj => ite_eq_left (congrFun h ⟨j,hj⟩)
      · rename_i h
        obtain ⟨j,hj⟩ := Function.ne_iff.mp h
        exact prod_eq_zero j.property (ite_eq_right hj)
    have hs : selectAt s (y + shift s i) z =
        selectAt s y z + fun u => ∏ j ∈ s u, l j := by
      funext u
      exact congrArg (selectAt s y z u + ·) (mon (s u)).symm
    apply Eq.trans (b:=x z * ∏ j, l j)
    · rw [← hf (selectAt s y z) l,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [hs,mon (r t)]
      by_cases h : restrictTo z (r t) = restrictTo i (r t) <;> simp [h,mul_add]
    · have he : restrictTo z univ = restrictTo i univ ↔ z = i :=
        ⟨fun h => funext fun j => congrFun h ⟨j,mem_univ _⟩,
          fun h => congrArg (fun a => restrictTo a univ) h⟩
      simp only [mon,he,mul_ite,mul_one,mul_zero]
  · simp

end DirectedSteiner.Fixed.Binary.Design
