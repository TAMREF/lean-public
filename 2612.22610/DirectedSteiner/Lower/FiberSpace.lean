import DirectedSteiner.Fixed.OddReader
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

/- The subset-sum fibers in the correlation argument of Ball, Podolskii and
Prior, arXiv:2612.15483, section 4. A uniform extra offset treats the zero
input and the nonzero inputs together. -/

abbrev Cube (b : ℕ) := Fin b → Bool
abbrev Low (b d : ℕ) := {S : Finset (Fin b) // S.card ≤ d}
abbrev Key (b m : ℕ) := ZMod m × (Fin b → ZMod m)

def hash (w : Key b m) (x : Cube b) :=
  w.1 + ∑ i, if x i then w.2 i else 0

def parity (S : Finset (Fin b)) (x : Cube b) : ℤ :=
  ∏ i ∈ S, if x i then -1 else 1

def gram (d : ℕ) (w : Key b m) (r : ZMod m) : Matrix (Low b d) (Low b d) ℤ :=
  fun i j => ∑ x : Cube b, if hash w x = r then parity i.val x * parity j.val x else 0

def error (d : ℕ) (w : Key b m) [NeZero m] : ℤ :=
  ∑ r : ZMod m, ∑ i : Low b d, ∑ j : Low b d,
    ((m:ℤ)*gram d w r i j - if i = j then (2:ℤ)^b else 0)^2


end DirectedSteiner.Fixed.Odd.Construction
