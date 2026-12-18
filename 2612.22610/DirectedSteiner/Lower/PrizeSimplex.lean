import DirectedSteiner.Weights.Training
import DirectedSteiner.Lower.DensityStep

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

abbrev Arm (V : Type) := Σ _t : V, List V

variable {V : Type} [Fintype V] (M : Market V) (p : V → ℝ)

def arms : Finset (Arm V) := (M.G.terminals.filter fun t => 1 ≤ p t).sigma M.leaves

def simplex (y : Arm V → ℝ) :=
  (∀ i ∈ arms M p, 0 ≤ y i) ∧ ∑ i ∈ arms M p, y i = 1

def shares (y : Arm V → ℝ) : Shares V :=
  fun t o => if 1 ≤ p t then y ⟨t,o⟩ / p t else 0

def partialAlloc (y : Arm V → ℝ) : Allocation V where
  cap w := if w = [] then 1 else (M.allocation (shares p y)).cap w
  mass := M.mass (shares p y)

def objective (y : Arm V → ℝ) := M.value (shares p y)

def gradient (y : Arm V → ℝ) (i : Arm V) :=
  M.loss (shares p y) i.1 i.2 / p i.1

def simplexGame : MW.Experts Unit (Arm V) where
  labels := {()}
  arms _ := arms M p
  loss w _ := gradient M p (MW.prob (arms M p) (w ()))


end DirectedSteiner.Rounding.Prize
