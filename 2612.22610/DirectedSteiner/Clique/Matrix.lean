import DirectedSteiner.Clique.Copies
import Mathlib.Data.ZMod.Basic

/-! The binary matrix image test. Equality or loss of one dimension
is certified by the exact size of each fiber over a reachable output. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


abbrev Bit := ZMod 2
abbrev Dim (d : ℕ) := Fin d
abbrev Entry (d : ℕ) := Dim d × Dim d
abbrev Matrix (d : ℕ) := Entry d → Bit
abbrev Vector (d : ℕ) := Dim d → Bit
abbrev Pair (d : ℕ) := Vector d × Vector d

namespace Matrix
variable {d : ℕ}

def mul (s : Matrix d) (x : Vector d) (i : Fin d) := ∑ j, s (i,j) * x j

def encode (s : Matrix d) (x : Vector d) : Pair d := (x,mul s x)

def codes (s : Matrix d) := univ.image (encode s)

def read (p : Entry d) (b : Bit) (a : Pair d) : Vector d :=
  Function.update a.1 p.2 (a.2 p.1 + (1-b) * a.1 p.2)

def test (s : Matrix d) (p : Entry d) (b : Bit) (x : Vector d) := read p b (encode s x)

def loss (s : Matrix d) (p : Entry d) (b : Bit) := if s p = b then 0 else 1

theorem size (s : Matrix d) : (codes s).card = Fintype.card (Vector d) :=
  (card_image_of_injective _ (show Function.Injective (encode s) from
    fun _ _ he => (Prod.mk.inj he).1)).trans card_univ

theorem bit : ∀ a b : Bit, a+(1-b) = if a = b then 1 else 0 := by decide

variable (s : Matrix d) (p : Entry d) (b : Bit) {x y : Vector d}

theorem other (x : Vector d) (j : Dim d) (hj : j ≠ p.2) : test s p b x j = x j :=
  Function.update_of_ne hj _ _

theorem main (x : Vector d) : test s p b x p.2 =
    (∑ j ∈ univ.erase p.2, s (p.1,j)*x j) + (if s p = b then x p.2 else 0) := by
  rw [test,read,Function.update_self,encode]
  change mul s x p.1 + (1-b)*x p.2 = _
  rw [mul,← sum_erase_add _ _ (mem_univ p.2),add_assoc,← add_mul,bit]
  split <;> simp_all

theorem same (he : test s p b x = test s p b y) :
    ∀ j, j ≠ p.2 → x j = y j := by
  intro j hj
  rw [← other s p b x j hj,← other s p b y j hj,he]

theorem rest (h : ∀ j, j ≠ p.2 → x j = y j) :
    ∑ j ∈ univ.erase p.2, s (p.1,j)*x j = ∑ j ∈ univ.erase p.2, s (p.1,j)*y j :=
  sum_congr rfl fun j hj => congrArg _ (h j (mem_erase.mp hj).1)

theorem true_bit (h : s p = b) : Function.Injective (test s p b) := by
  intro x y he
  have ho := same s p b he
  funext j
  by_cases hj : j = p.2
  · subst j
    have hh := congrFun he p.2
    rw [main,main,rest s p ho,ite_eq_left h,ite_eq_left h] at hh
    exact add_left_cancel hh
  · exact ho j hj

theorem false_bit (h : s p ≠ b) : test s p b x = test s p b y ↔ ∀ j, j ≠ p.2 → x j = y j := by
  refine ⟨same s p b,fun ho => ?_⟩
  funext j
  by_cases hj : j = p.2
  · subst j
    rw [main,main,rest s p ho,ite_eq_right h,ite_eq_right h]
  · rw [other _ _ _ _ j hj,other _ _ _ _ j hj,ho j hj]

theorem fiber (h : s p ≠ b) (x : Vector d) :
    (univ.filter (fun y => test s p b y = test s p b x)).card = 2 := by
  let g (t : Bit) := Function.update x p.2 t
  have he : (univ.filter (fun y => test s p b y = test s p b x)) = univ.image g := by
    ext y
    rw [mem_filter,mem_image,false_bit s p b h]
    constructor
    · rintro ⟨_,ho⟩
      refine ⟨y p.2,mem_univ _,?_⟩
      funext j
      by_cases hj : j = p.2
      · subst j; exact Function.update_self ..
      · exact (Function.update_of_ne hj _ _).trans (ho j hj).symm
    · rintro ⟨t,_,rfl⟩
      exact ⟨mem_univ _,fun _ hj => Function.update_of_ne hj _ _⟩
  have hi : Function.Injective g := by
    intro i j he
    simpa only [g,Function.update_self] using congrFun he p.2
  rw [he,card_image_of_injective _ hi,card_univ,ZMod.card]

theorem image : ((codes s).image (read p b)).card * 2^(loss s p b) = Fintype.card (Vector d) := by
  rw [codes,image_image]
  change (univ.image (test s p b)).card * 2^(loss s p b) = _
  unfold loss
  split
  · rename_i h
    rw [card_image_of_injective _ (true_bit _ _ _ h),card_univ,pow_zero,mul_one]
  · rename_i h
    rw [pow_one,← card_univ]
    apply Copies.uniform
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact fiber s p b h x

theorem truthful (h : s p = b) : Set.BijOn (read p b) (codes s) Set.univ :=
  Copies.bijection (size s) (by simpa [loss,h] using image s p b)

end Matrix
end DirectedSteiner.Clique
