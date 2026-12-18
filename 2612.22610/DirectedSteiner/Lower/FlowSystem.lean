import DirectedSteiner.Lower.Moments
import DirectedSteiner.Lower.BoundedCosts
import DirectedSteiner.Clique.Polynomial
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Flow

abbrev Var (X T : Type) := Option T × (X × X)
abbrev Row (X T : Type) :=
  Unit ⊕ (Bool × Var X T) ⊕ (T × (X × X)) ⊕ X ⊕ (Bool × T × X)

variable {X T : Type} [Fintype X] (G : Layered X T)

def affine (h : Option (Var X T) → ℝ) : Row X T → ℝ
  | .inl _ => h none
  | .inr (.inl (pos,v)) =>
    if pos then h (some v) else h none - h (some v)
  | .inr (.inr (.inl (t,e))) =>
    h (some (none,e)) - h (some (some t,e))
  | .inr (.inr (.inr (.inl x))) =>
    h none - ∑ e ∈ incoming G x, h (some (none,e))
  | .inr (.inr (.inr (.inr (pos,t,x)))) =>
    let diff := (∑ e ∈ outgoing G x, h (some (some t,e))) -
      (∑ e ∈ incoming G x, h (some (some t,e))) -
      (if x = G.root then h none else 0) + (if x = G.term t then h none else 0)
    if pos then diff else -diff

def point (a : Var X T → Bool) : Option (Var X T) → ℝ
  | none => 1
  | some v => if a v then 1 else 0

def feasible (a : Var X T → Bool) := ∀ r, 0 ≤ affine G (point a) r

set_option maxHeartbeats 15000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

end DirectedSteiner.Lower.Flow
