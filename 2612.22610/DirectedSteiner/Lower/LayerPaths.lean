import DirectedSteiner.Lower.MomentSystem
import DirectedSteiner.Rounding.Spend

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X T)

def net : Rounding.Net X := ⟨G.root, univ.image G.term, G.arcs⟩

def edges (r : X) : List X → Arcs X
  | [] => ∅
  | v::p => insert (Rounding.atEnd r p,v) (edges r p)

def routed (y : Moments X T) (p : List X) (x : X) : ℝ :=
  if G.Valid (edges G.root p) then
    if h : ∃ t, G.term t = x then mixed y h.choose ∅ (edges G.root p) else 0
  else 0

def selected (y : Moments X T) (p : List X) : ℝ :=
  if G.Valid (edges G.root p) then y ((edges G.root p).image fun e => (none,e)) else 0

def allocation (y : Moments X T) : Rounding.Allocation X where
  cap p := if p.length = G.height then routed G y p (Rounding.atEnd G.root p) else selected G y p
  mass := routed G y

end DirectedSteiner.Lower.Flow
