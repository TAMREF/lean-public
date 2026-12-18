import GroupSteiner.CompressedTour.LinkList
import GroupSteiner.RecursiveSearch.Readout

/-! Executing the path readout on the interval and gap builders.
Defaults produce one direct link and never descend. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq G] {X : Space V} {C : Layout}
    {d : ℕ} {f : V → Finset G} {child : Next X C d G}

def readOrdinary (hc : ∀ t b, Printer (child t b) (Block.prints b f)) (s : ℕ)
    (g : Gap X C d) : Printer (ordinary child s g) (g.data f) := by
  unfold ordinary
  split
  · rename_i hi
    exact (hc s g.block).convert (g.from_child hi)
  · exact Printer.leaf [(g.left.label,g.right.label)]
      (fun a ha => by rw [subset_empty.mp ha]; exact g.direct)

def readStage (u : V) (hc : ∀ t b, Printer (child t b) (Block.prints b f))
    (s h : ℕ) (hh : C.P.p ≤ h) (g : Gap X C d) :
    Printer (stage u child s h hh g) (g.data f) := by
  rw [stage]
  split
  · rename_i hs
    refine Printer.node (K:=fun e => (g.piece u h e).data f) ?_
      ⟨[(g.left.label,g.right.label)],g.direct⟩ ?_
    · intro e
      dsimp only
      split
      · exact readStage u hc (s-h) (2*h) (by omega) (g.piece u h e)
      · exact readOrdinary hc _ (g.piece u h e)
    · intro l a z hp hl
      exact (printed_path g u h f hp hl).resolve_left (fun he => (g.graph u h).distinct he.1)
  · exact Printer.leaf [(g.left.label,g.right.label)]
      (fun a ha => by rw [subset_empty.mp ha]; exact g.direct)
termination_by s
decreasing_by have := C.P.hp; omega

def readInterval (f : V → Finset G) (d s : ℕ) (b : Block X C d) :
    Printer (interval f d s b) (b.prints f) := by
  cases d with
  | zero =>
    rw [interval]
    exact Printer.leaf [(b.start,b.stop)]
      (fun a ha => ⟨.link _ _,rfl,b.fits,C.links_pos _,ha⟩)
  | succ d =>
    rw [interval]
    split
    · rename_i hc
      exact (readStage b.start (child:=interval f d) (fun t z => readInterval f d t z)
        s C.P.p le_rfl (b.full hc)).convert Block.from_full
    · exact Printer.leaf [(b.start,b.stop)]
        (fun a ha => ⟨.link _ _,rfl,b.fits,C.links_pos _,ha.trans (empty_subset _)⟩)
termination_by d

def readProblem (X : Space V) (C : Layout) (f : V → Finset G) (r : V) :=
  readInterval f C.D C.P.S (rootBlock X C r)

end GroupSteiner.Tour
