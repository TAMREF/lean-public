import DirectedSteiner.Fixed.Tower
import DirectedSteiner.SAT.Sampling

/-! The coefficient table and the code-valued answer to a shared query. -/

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DirectedSteiner.Fixed

abbrev Exps (d b : ℕ) := Fin d → Fin b
abbrev Symbol (K : Type) (d b w : ℕ) := Exps d b → Vec K w
abbrev Query (K : Type) (d w : ℕ) := Fin d → Vec K w

variable {K : Type} [Field K] {d b w m : ℕ}

def powers (v : Exps d b) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (v i).val)

theorem distinct : Function.Injective (@powers d b) := by
  intro x y h
  exact funext fun i => Fin.ext (congrArg (fun p : Fin d →₀ ℕ => p i) h)

theorem exp_sum (v : Exps d b) : (powers v).sum (fun _ n => n) ≤ d*b := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact (sum_le_sum (s:=univ) (g:=fun _ => b) (fun i _ => (v i).isLt.le)).trans_eq (by simp)

namespace Code

variable {D : ℕ} (A : Code K D w m)

theorem power_mem (y : Vec K w) (n : ℕ) : (A.E y)^n ∈ A.family n := by
  induction n with
  | zero => rw [pow_zero]; exact A.constants
  | succ n ih => rw [pow_succ]; exact A.products ih (A.single y)

theorem product_mem (v : Exps d b) (y : Query K d w) (s : Finset (Fin d)) :
    (∏ i ∈ s, A.E (y i) ^ (v i).val) ∈ A.family (∑ i ∈ s, (v i).val) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact A.constants
  | @insert i s h ih =>
    rw [prod_insert h,sum_insert h]
    exact A.products (A.power_mem ..) ih

variable (B : Code K (d*b) w m)

def poly (x : Symbol K d b w) (j : Fin m) :=
  ∑ v : Exps d b, monomial (powers v) (B.E (x v) j)

theorem coefficient (x : Symbol K d b w) (j : Fin m) (v : Exps d b) :
    (B.poly x j).coeff (powers v) = B.E (x v) j := by
  rw [poly,coeff_sum]
  simp only [coeff_monomial,distinct.eq_iff,sum_ite_eq,mem_univ,ite_true]

theorem degree (x : Symbol K d b w) (j : Fin m) : (B.poly x j).totalDegree ≤ d*b := by
  apply totalDegree_finsetSum_le
  intro v _
  exact (totalDegree_monomial_le ..).trans (exp_sum v)

def point (c : Query K d w) (j : Fin m) : SAT.Point K d := fun i => B.E (c i) j

def answer (c : Query K d w) : Symbol K d b w →ₗ[K] Vec K m where
  toFun x j := eval (B.point c j) (B.poly x j)
  map_add' x y := by
    funext j
    simp only [poly,Pi.add_apply,map_add,sum_add_distrib]
  map_smul' r x := by
    funext j
    simp only [poly,map_sum,eval_monomial,Pi.smul_apply,map_smul,smul_eq_mul,
      RingHom.id_apply,mul_sum,mul_assoc]

theorem truthful (x : Symbol K d b w) (c : Query K d w) :
    B.answer c x ∈ B.family (d*b+1) := by
  have he : B.answer c x =
      ∑ v : Exps d b, (∏ i, B.E (c i)^(v i).val) * B.E (x v) := by
    funext j
    change eval (B.point c j) (B.poly x j) = _
    rw [poly,map_sum]
    simp only [Finset.sum_apply]
    apply sum_congr rfl
    intro v _
    rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Pi.mul_apply]
    simp only [Finset.prod_apply]
    rw [mul_comm]
    rfl
  rw [he]
  apply Submodule.sum_mem
  intro v _
  have h := exp_sum v
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact B.nested (Nat.add_le_add_right h 1)
    (B.products (B.product_mem v c univ) (B.single (x v)))

end Code
end DirectedSteiner.Fixed
