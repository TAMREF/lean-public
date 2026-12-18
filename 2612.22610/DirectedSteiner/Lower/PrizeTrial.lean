import DirectedSteiner.Lower.PrizeStart
import DirectedSteiner.Lower.DensityIteration

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def priceFactor (k j : ℕ) : ℝ := 8 * ((j:ℝ)+1) * j * inner k j 0
def ratio (k j : ℕ) : ℝ := 2 + 8 * priceFactor k j

def isCut (H : Net V) (c : Cost V) (p : V → ℝ) (A : Arcs V) (D : ℝ)
    (x : V × Arcs V) :=
  Reach H.root A x.1 ∧ x.2 ⊆ A ∧ c.bill x.2 ≤ D ∧
  value H p A ≤ (1 + (⌊2*c.bill A / D⌋₊ : ℝ)) * value ⟨x.1,H.terminals,x.2⟩ p x.2

def attach (G : Net V) (c : Cost V) (H : Net V) (p : V → ℝ) (A : Arcs V) (D : ℝ) :=
  if h : ∃ x, isCut H c p A D x then G.route c G.root h.choose.1 ∪ h.choose.2 else ∅

def trial (G : Net V) (c : Cost V) (p : V → ℕ) (k j : ℕ)
    (v : V) (R W D q : ℝ) : Arcs V :=
  let H := ball G c R v
  let f := fun t => (p t : ℝ)
  attach G c H f (dense H c f k j W q) D


end DirectedSteiner.Rounding.Prize
