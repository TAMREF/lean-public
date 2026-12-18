import DirectedSteiner.Lower.CanopyTrace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def inside (G : Net V) (c : Cost V) (B : ℝ) (v : V) :=
  Reach G.root G.arcs v ∧ G.dist c G.root v ≤ B

def ball (G : Net V) (c : Cost V) (B : ℝ) (v : V) : Net V :=
  ⟨v, G.terminals, G.arcs.filter fun e => inside G c B e.2⟩

def subgraph (G : Net V) (A : Arcs V) : Net V := ⟨G.root,G.terminals,A⟩


end DirectedSteiner.Rounding.Prize
