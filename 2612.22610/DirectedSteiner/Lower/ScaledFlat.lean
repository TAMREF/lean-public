import DirectedSteiner.Lower.SignSpace
import DirectedSteiner.Lower.DegreeTools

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

def scaled (q : ℕ → K[X]) (m d : ℕ) (z : K) (y : Fin m → K) :=
  z^(m+2*d) * flat q m d (fun i => z⁻¹ * y i)

theorem scaled_degree {g : L → A → K} {q : ℕ → K[X]} (h : Corrections q)
    {y : Fin m → A → K} (hy : ∀ i, y i ∈ degSpace g 1) (d : ℕ) (z : K) :
    (fun x => scaled q m d z (fun i => y i x)) ∈ degSpace g (m+2*d) := by
  have hy' : ∀ i, (fun x => z⁻¹ * y i x) ∈ degSpace g 1 :=
    fun i => (degSpace g 1).smul_mem z⁻¹ (hy i)
  exact (degSpace g (m+2*d)).smul_mem (z^(m+2*d)) (flat_degree h hy' d)

end DirectedSteiner.Fixed.Odd.Construction
