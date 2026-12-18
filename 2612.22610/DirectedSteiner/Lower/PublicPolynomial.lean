import DirectedSteiner.Lower.ScaledFlat

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {I L A K : Type} [Field K]

def expose (u : I → Bool) (pad : I → L → K) (c : L → Bool) : I → L → K :=
  fun i l => pad i l + sg (u i) * bitVal (c l)

def pub [Fintype I] (q : ℕ → K[X]) (θ : I → K) (μ : (I → Bool) → K)
    (d : ℕ) (t : Fin m → L) (u : I → Bool) (v : I → L → K) : K :=
  chi univ u * ∑ σ : I → Bool, μ (flips u σ) * scaled q m d (linearForm θ (flips u σ))
    (fun k => ∑ i, θ i * sg (σ i) * v i (t k))

def gens (K : Type) [Field K] (g : L → A → Bool) (i : L) (a : A) : K := bitVal (g i a)


end DirectedSteiner.Fixed.Odd.Construction
