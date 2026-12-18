import DirectedSteiner.Lower.TopCoefficient
import Mathlib.Algebra.Polynomial.Degree.Lemmas

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

/-- Polynomial functions of total degree at most d in the specified generators. -/
def degSpace {A I K : Type} [Field K] (g : I → A → K) (d : ℕ) : Submodule K (A → K) :=
  Submodule.span K {f | ∃ m ≤ d, ∃ t : Fin m → I, f = fun x => ∏ i, g (t i) x}

def bitVal {K : Type} [Field K] (c : Bool) : K := if c then 1 else 0

def Corrections {K : Type} [Field K] (q : ℕ → K[X]) :=
  (∀ i, (q i).natDegree ≤ 2*i+1) ∧
  (∀ i c, X^i ∣ (q i).comp (C (bitVal c) + X)) ∧
  (∀ i c, X^(i+1) ∣ (∑ j ∈ range (i+1), (q j).comp (C (bitVal c) + X)) - C (bitVal c))

def flat {K : Type} [Field K] (q : ℕ → K[X]) : (m : ℕ) → ℕ → (Fin m → K) → K
  | 0, _, _ => 1
  | m+1, d, y => ∑ j ∈ range (d+1), (q j).eval (y 0) * flat q m (d-j) (fun i => y i.succ)

def along {K : Type} [Field K] (q : ℕ → K[X]) :
    (m : ℕ) → ℕ → (Fin m → Bool) → (Fin m → K) → K[X]
  | 0, _, _, _ => 1
  | m+1, d, c, b => ∑ j ∈ range (d+1),
      (q j).comp (C (bitVal (c 0)) + X * C (b 0)) *
        along q m (d-j) (fun i => c i.succ) (fun i => b i.succ)


end DirectedSteiner.Fixed.Odd.Construction
