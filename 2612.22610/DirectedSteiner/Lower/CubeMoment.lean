import Mathlib.Algebra.Field.ZMod
import DirectedSteiner.Lower.CubeSlice
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

abbrev Joint (b p : ℕ) := Cube b → Cube b → ZMod p

def Fiber (w : Key b m) (d : ℕ) (r : ZMod m) (a : Joint b p) :=
  (∀ x y, linearForm (theta (p:=p) w) (Sum.elim x y) ≠ level w r → a x y = 0) ∧
  (∀ x y (e : Equiv.Perm (Fin b)), a x (y ∘ e) = a x y) ∧
  ∀ S : Finset (Fin b), S.card ≤ d → ∑ x, ∑ y, a x y * (parity S x : ZMod p) = 1

def moment (a : Joint b p) (S T : Finset (Fin b)) : ZMod p :=
  ∑ x, ∑ y, a x y * (parity S x : ZMod p) * (parity T y : ZMod p)

def toggle (S : Finset (Fin b)) (i : Fin b) :=
  if i ∈ S then S.erase i else insert i S


end DirectedSteiner.Fixed.Odd.Construction
