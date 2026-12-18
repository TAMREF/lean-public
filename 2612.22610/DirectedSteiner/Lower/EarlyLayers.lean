import DirectedSteiner.Lower.TestRows

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def Ranked (G : Net V) (r : V → ℕ) (H : ℕ) :=
  r G.root = 0 ∧ (∀ t ∈ G.terminals, r t ≤ H) ∧ ∀ e ∈ G.arcs, r e.2 = r e.1 + 1

def UniqueSteps {A : Arcs V} {S : Shape} (P : Paths G A S) (r : V → ℕ) :=
  ∀ i, i < S.levels → ∀ e, ∃ w : List V, ∀ t ∈ G.terminals, e ∈ P.arc i t →
    r e.1 = i ∧ P.node (i+1) t = w

def LayerPlan (G : Net V) (r : V → ℕ) (S : Shape) (x : Vector V) (C : Copy V) :=
  G.Base x ∧ C.Constraints G x S ∧ ∀ i, i < S.levels → ∀ e ∈ G.arcs,
    (∑ w ∈ words V (i+1), C.flow w e) ≤ if r e.1 = i then x e else 0


end DirectedSteiner.Rounding.FiniteLP
