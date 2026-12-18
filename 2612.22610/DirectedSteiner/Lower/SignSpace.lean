import DirectedSteiner.Lower.JointCorrelation
import DirectedSteiner.Lower.FiberPrime
import DirectedSteiner.Lower.FlatSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {I : Type} 

def sg {K : Type} [Ring K] (c : Bool) : K := if c then -1 else 1

def chi {K : Type} [CommRing K] (S : Finset I) (x : I → Bool) : K := ∏ i ∈ S, sg (x i)

def flips (u v : I → Bool) := fun i => xor (u i) (v i)

def Correlates [Fintype I] (θ : I → ZMod p) (d D : ℕ) (μ : (I → Bool) → ZMod p) :=
  (∀ x, linearForm θ x = 0 → μ x = 0) ∧
  (∑ x, μ x * (linearForm θ x)^D = 1) ∧
  ∀ S : Finset I, S.card ≤ d → ∀ e : ℕ, e+d<D →
    ∑ x, μ x * chi S x * linearForm θ x ^ e = 0


end DirectedSteiner.Fixed.Odd.Construction
