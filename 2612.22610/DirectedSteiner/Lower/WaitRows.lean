import DirectedSteiner.Lower.WaitGraph

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow.Early
open Matrix

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X Empty) (t : T ↪ X)

def extendRow (a : Option (Var X T) → ℝ) : Option (Var (V G) T) → ℝ
  | none => a none
  | some (i,e) =>
    if e = arc G (e.1.1,e.2.1) then a (some (i,(e.1.1,e.2.1)))
    else if ∀ j, i = some j → e.1.1 = t j then a none else 0

def rows (a : Option (Var X T) → ℝ) : Row X T → ℝ
  | .inl _ => a none
  | .inr (.inl (pos,v)) => if pos then a (some v) else a none - a (some v)
  | .inr (.inr (.inl (i,e))) => a (some (none,e)) - a (some (some i,e))
  | .inr (.inr (.inr (.inl x))) => a none - ∑ e ∈ incoming G x, a (some (none,e))
  | .inr (.inr (.inr (.inr (pos,i,x)))) =>
    let diff := (∑ e ∈ outgoing G x, a (some (some i,e))) -
      (∑ e ∈ incoming G x, a (some (some i,e))) -
      (if x = G.root then a none else 0) + (if x = t i then a none else 0)
    if pos then diff else -diff

def earlySA (d : ℕ) (y : Moments X T) :=
  y ∅ = 1 ∧ ∀ A B : Finset (Var X T), A.card + B.card ≤ d →
    ∀ r, 0 ≤ rows G t (literal y A B) r

def earlySOS (d : ℕ) (y : Moments X T) :=
  y ∅ = 1 ∧ ∀ r, (Matrix.of fun A B : Mono (Var X T) d =>
    rows G t (positive y (A.val ∪ B.val)) r).PosSemidef


end DirectedSteiner.Lower.Flow.Early
