import GroupSteiner.Main.Meter
import GroupSteiner.Main.Comparisons
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The same polynomial applies to every graph. Exchange comparison
products may have exponentially large values, but their binary lengths
are bounded by a second fixed polynomial. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Search Tour Polynomial

private def formula (D F H R : ℕ) : Polynomial ℕ :=
  let m := X
  let b := (Polynomial.C 64*m)^4*m
  let bound := b^D + b^F*(b^H + m^5) + (Polynomial.C 2*(Polynomial.C 64*m)^8+1)*m
  m^5 + (Polynomial.C 3*m+1) * (m^5 + Polynomial.C R*m*m * bound)

private theorem formula_eval (D F H R m : ℕ) :
    (formula D F H R).eval m =
      m^5 + (3*m+1)*(m^5 + R*m*m*(callBase m^D +
        callBase m^F * (callBase m^H + m^5) + (2*(64*m)^8+1)*m)) := by
  simp only [formula,callBase,eval_add,eval_mul,eval_pow,eval_one,eval_X,eval_C]

def workPolynomial := formula totalDegree searchDegree scaleDegree roundsConstant

theorem work_polynomial (m : ℕ) : workPolynomial.eval m = workPoly m :=
  formula_eval totalDegree searchDegree scaleDegree roundsConstant m

def scorePolynomial : Polynomial ℕ :=
  let b := (Polynomial.C 64*X)^4*X
  (b^scaleDegree + 1)^3

theorem score_polynomial (m : ℕ) :
    scorePolynomial.eval m = (callBase m ^ scaleDegree + 1)^3 := by
  simp only [scorePolynomial,eval_pow,eval_add,eval_mul,eval_one,eval_X,eval_C]
  rfl

namespace Instance
variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] (I : Instance V E G)

theorem row_bits {W H : Type} [Fintype H] {h : ℕ} {D : DAG W H}
    (bd : D.Bounds I.integral.layout.P h) (hs : h < I.integral.layout.P.q)
    {S : Finset (Plan H)} (hv : S ⊆ records I.integral.layout.P D) [Nonempty S]
    {t : ℕ} (ht : t ≤ I.integral.layout.P.T) {α : Type}
    (X Y Z : S → Word α t) :
    numerator Y * denominator X Z ≤ 2 ^ scorePolynomial.eval I.size := by
  let P := I.integral.layout.P
  let k := Fintype.card G
  have hb : scale P k ≤ callBase I.size ^ scaleDegree :=
    (scale_pow P k).trans (Nat.pow_le_pow_left I.base_bound _)
  have hm : Fintype.card S ≤ scale P k := by
    rw [Fintype.card_coe]
    exact (card_le_card hv).trans ((card_filter_le _ _).trans (list_work bd hs k))
  have hd : t ≤ scale P k := ht.trans ((Nat.le_succ _).trans (ticks_le_scale P k))
  rw [score_polynomial]
  exact score_bits (hm.trans hb) (hd.trans hb) X Y Z

theorem work [DecidableEq G] : I.integral.sites ≤ workPolynomial.eval I.size := by
  rw [work_polynomial]
  exact I.sites_bound

end Instance
end GroupSteiner
