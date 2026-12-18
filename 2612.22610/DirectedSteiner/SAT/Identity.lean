import DirectedSteiner.SAT.Parameters
import Mathlib.Algebra.MvPolynomial.Degrees

/-! A distinct monomial for each occurrence. The coefficient sums the two
endpoint bits in characteristic two, even within a single group. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


open MvPolynomial
namespace Book

variable {s h d b : ℕ} {F : Formula s} (A : Book F d b)

def powers (e : F.Occ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (A.label e i).val)

theorem distinct : Function.Injective A.powers := by
  intro x y hxy
  apply A.label.injective
  exact funext (fun i => Fin.ext (congrArg (fun p : Fin d →₀ ℕ => p i) hxy))

theorem exponent (e : F.Occ) : (A.powers e).sum (fun _ n => n) ≤ d*b-1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hd := A.positive
  have hb := A.base
  calc
    _ ≤ ∑ _ : Fin d, (b-1) := by
      apply sum_le_sum
      intro i _
      exact Nat.le_sub_one_of_lt (A.label e i).isLt
    _ = d*(b-1) := by simp
    _ ≤ _ := by rw [Nat.mul_sub,mul_one]; omega

variable (K : Type) [Field K] [CharP K 2]

def liftBit : Bit →+* K := ZMod.castHom (dvd_refl 2) K

theorem xor (x y : Bit) : liftBit K x + liftBit K y = 0 ↔ x = y := by
  rw [← map_add,← map_zero (liftBit K), liftBit, (ZMod.castHom_injective (n:=2) (R:=K)).eq_iff]
  exact (by decide : ∀ u v : Bit, u+v = 0 ↔ u = v) x y

variable [NeZero h]

def part (i : Fin h) (x : F.Choice i) (e : F.Occ) : K :=
  if group h e.1 = i then liftBit K (x.val (F.slot h e)) else 0

def localPoly (i : Fin h) (x : F.Choice i) : MvPolynomial (Fin d) K :=
  ∑ e : F.Occ, monomial (A.powers e) (part K i x e + part K i x (F.peer e))

def poly (v : F.Plan h) := ∑ i, A.localPoly K i (v i)

theorem local_degree (i : Fin h) (x : F.Choice i) :
    (A.localPoly K i x).totalDegree ≤ d*b-1 := by
  apply totalDegree_finsetSum_le
  intro e _
  exact (totalDegree_monomial_le _ _).trans (A.exponent e)

theorem bound (v : F.Plan h) : (A.poly K v).totalDegree ≤ d*b-1 :=
  totalDegree_finsetSum_le (fun i _ => A.local_degree K i (v i))

theorem sum_part (v : F.Plan h) (e : F.Occ) :
    (∑ i, part K i (v i) e) = liftBit K (F.bit v e) := by
  simp [part,Formula.bit]

theorem expand (v : F.Plan h) :
    A.poly K v = ∑ e : F.Occ, monomial (A.powers e)
      (liftBit K (F.bit v e) + liftBit K (F.bit v (F.peer e))) := by
  unfold poly localPoly
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← map_sum,sum_add_distrib,sum_part,sum_part]

theorem coefficient (v : F.Plan h) (e : F.Occ) :
    (A.poly K v).coeff (A.powers e) =
      liftBit K (F.bit v e) + liftBit K (F.bit v (F.peer e)) := by
  rw [A.expand,coeff_sum]
  simp only [coeff_monomial,A.distinct.eq_iff,sum_ite_eq,mem_univ,ite_true]

theorem identity (v : F.Plan h) : A.poly K v = 0 ↔ F.consistent v := by
  constructor
  · intro hp e
    rw [← xor K,← A.coefficient,hp,AddMonoidAlgebra.coeff_zero,zero_apply]
  · intro hv
    rw [A.expand]
    apply sum_eq_zero
    intro e _
    rw [(xor K _ _).mpr (hv e),map_zero]

theorem satisfiable (h : ℕ) [NeZero h] :
    F.Sat ↔ ∃ v : F.Plan h, A.poly K v = 0 := by
  simp only [A.identity,F.sat_iff h]

end Book
end DirectedSteiner.SAT
