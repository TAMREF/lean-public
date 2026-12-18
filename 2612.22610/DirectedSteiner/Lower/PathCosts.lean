import DirectedSteiner.Lower.LayerPaths

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X T)

def pathCharge (a : Allocation X) (e : X × X) : ℝ :=
  ∑ i ∈ range G.height, ∑ w ∈ words X (i+1),
    if (fromEnd G.root w, atEnd G.root w) = e then a.cap w else 0

def supported (a : Allocation X) :=
  ∀ i, i < G.height → ∀ w ∈ words X (i+1),
    (fromEnd G.root w, atEnd G.root w) ∉ G.arcs → a.cap w = 0

end DirectedSteiner.Lower.Flow
