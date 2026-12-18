import DirectedSteiner.Lower.FiberSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def balanced (w : Key b m) (r : ZMod m) (d : ℕ) (σ : Cube b → ZMod p) :=
  (∀ x, hash w x ≠ r → σ x = 0) ∧
  ∀ S : Finset (Fin b), S.card ≤ d → ∑ x, σ x * (parity S x : ZMod p) = 1


end DirectedSteiner.Fixed.Odd.Construction
