import DirectedSteiner.SAT.Sampling
import Mathlib.LinearAlgebra.Lagrange

/-! Restriction of an arbitrary multivariate polynomial to a polynomial curve. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


open Polynomial

variable {K : Type} [Field K] {d D U : ℕ}

def substCurve (g : Fin d → K[X]) :=
  MvPolynomial.eval₂Hom (σ:=Fin d) (R:=K) C g

theorem subst_eval (g : Fin d → K[X]) (p : MvPolynomial (Fin d) K) (x : K) :
    (substCurve g p).eval x = MvPolynomial.eval (fun i => (g i).eval x) p := by
  change evalRingHom x (MvPolynomial.eval₂Hom C g p) = _
  rw [MvPolynomial.map_eval₂Hom,show (evalRingHom x).comp C = RingHom.id K by ext; simp]
  rfl

theorem subst_degree (g : Fin d → K[X]) (hg : ∀ i, (g i).natDegree ≤ U)
    (p : MvPolynomial (Fin d) K) (hp : p.totalDegree ≤ D) :
    (substCurve g p).natDegree ≤ D*U := by
  rw [p.as_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  rw [substCurve,MvPolynomial.eval₂Hom_monomial]
  apply (natDegree_mul_le ..).trans
  rw [natDegree_C,zero_add,Finsupp.prod]
  refine (natDegree_prod_le ..).trans ?_
  calc
    _ ≤ ∑ i ∈ m.support, m i * U := by
      apply sum_le_sum
      intro i _
      rw [natDegree_pow]
      exact Nat.mul_le_mul_left _ (hg i)
    _ = m.sum (fun _ n => n) * U := by rw [Finsupp.sum,sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree hm).trans hp)

end DirectedSteiner.SAT
