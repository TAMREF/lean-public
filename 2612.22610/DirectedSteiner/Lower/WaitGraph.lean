import DirectedSteiner.Lower.LiftUpper

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow.Early
open Matrix

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X Empty) (t : T ↪ X)

abbrev V (G : Layered X Empty) := X × Fin (G.height+1)

def orig (x : X) : V G := (x,⟨G.rank x,Nat.lt_succ_of_le (G.last x)⟩)
def stop (x : X) : V G := (x,Fin.last _)
def arc (e : X × X) : V G × V G := (orig G e.1, orig G e.2)

def wait (u v : V G) :=
  u.1 = v.1 ∧ G.rank u.1 ≤ u.2.val ∧ v.2.val = u.2.val+1

def network : Layered (V G) T where
  root := orig G G.root
  term := ⟨fun i => stop G (t i), fun _ _ h => t.injective (congrArg Prod.fst h)⟩
  rank v := v.2.val
  height := G.height
  price := G.price
  link u v := (u = orig G u.1 ∧ v = orig G v.1 ∧ G.link u.1 v.1) ∨ wait G u v
  start := G.start
  finish _ := rfl
  last v := Nat.le_of_lt_succ v.2.isLt
  up := by
    rintro u v (⟨hu,hv,h⟩|hw)
    · exact (congrArg (fun w : V G => w.2.val) hv).trans
        ((G.up h).trans (congrArg (fun w : V G => w.2.val+1) hu).symm)
    · exact hw.2.2

def cost (c : Rounding.Cost X) : Rounding.Cost (V G) where
  val e := if e = arc G (e.1.1,e.2.1) then c.val (e.1.1,e.2.1) else 0
  pos e := by split <;> first | exact c.pos _ | exact le_rfl

def project (B : Arcs (V G)) := G.arcs.filter fun e => arc G e ∈ B

def oldBill (y : Moments X T) (c : Rounding.Cost X) :=
  ∑ e ∈ G.arcs, c.val e * y {(none,e)}


end DirectedSteiner.Lower.Flow.Early
