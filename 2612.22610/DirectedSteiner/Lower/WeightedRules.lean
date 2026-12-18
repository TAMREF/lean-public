import DirectedSteiner.Rounding.Spend

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

structure PartialRules (a : Allocation V) (G : Net V) (j : ℕ) : Prop where
  top : a.cap [] = 1
  bounds : ∀ p : List V, p.length ≤ j → 0 ≤ a.cap p ∧ ∀ t, 0 ≤ a.mass p t ∧ a.mass p t ≤ a.cap p
  child : ∀ p : List V, p.length < j → ∀ v, a.cap (v::p) ≤ a.cap p
  add : ∀ p : List V, p.length < j → a.mass p = ∑ v : V, a.mass (v::p)
  leaf : ∀ p : List V, p.length = j → ∀ t,
    a.mass p t = if t = atEnd G.root p then a.cap p else 0
  labels : ∀ p : List V, p.length ≤ j → ∀ t ∉ G.terminals, a.mass p t = 0

def gain (p : V → ℝ) (S : Finset V) := ∑ t ∈ S, p t

def hits (G : Net V) (A : Arcs V) := G.terminals.filter (Reach G.root A)

def value (G : Net V) (p : V → ℝ) (A : Arcs V) := gain p (hits G A)

def normalized (a : Allocation V) (G : Net V) (p : V → ℝ) :=
  ∑ t ∈ G.terminals, p t * a.mass [] t = 1


end DirectedSteiner.Rounding.Prize
