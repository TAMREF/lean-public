import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

theorem leading_weights [Fact p.Prime] [NeZero m] {z : ZMod m → ZMod p}
    (hz : Function.Injective z) {D : ℕ} (hd : D < m) :
    ∃ a : ZMod m → ZMod p, (∑ r, a r * z r ^ D) = 1 ∧
      ∀ P : Polynomial (ZMod p), P.natDegree < D → ∑ r, a r * P.eval (z r) = 0 := by
  let a := fun i => (Lagrange.basis univ z i).coeff D
  have get (P : Polynomial (ZMod p)) (hP : P.natDegree < m) :
      (∑ i, a i * P.eval (z i)) = P.coeff D := by
    have hl : P.degree < ↑(univ : Finset (ZMod m)).card := by
      rw [card_univ,ZMod.card]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP)
    have he := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff D)
      (Lagrange.eq_interpolate hz.injOn hl)
    simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,a,
      mul_comm (P.eval _)] using he.symm
  refine ⟨a,?_,fun P hP => (get P (hP.trans hd)).trans (coeff_eq_zero_of_natDegree_lt hP)⟩
  simpa using get (X^D) (by simpa)

end DirectedSteiner.Fixed.Odd.Construction
