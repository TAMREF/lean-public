import DirectedSteiner.Lower.WeightedRules
import DirectedSteiner.Rounding.Compression

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def walkCost (c : Cost V) : Canopy V → ℝ
  | .leaf e => c.bill e.path
  | .fork e a b => c.bill e.path + walkCost c a + walkCost c b

def covers (r : V) (A : Arcs V) (U : Finset V) := ∀ t ∈ U, Reach r A t

def piece (c : Cost V) (r : V) (A : Arcs V) (U : Finset V) (b : ℝ) :=
  ∃ (v : V) (D : Arcs V), Reach r A v ∧ D ⊆ A ∧ c.bill D ≤ b ∧ covers v D U


end DirectedSteiner.Rounding.Prize
