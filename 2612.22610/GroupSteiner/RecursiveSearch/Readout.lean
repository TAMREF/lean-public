import GroupSteiner.RecursiveSearch.Printer

/-! Reuse a readout when each certified list also has a second
interpretation. This is used at the boundary between two length units. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search.Printer

variable {G W : Type} [Fintype G] [DecidableEq G] {P : Params} {s : ℕ}
    {K L : Meaning G W} {p : Problem P G s}

def convert (a : Printer p K) (h : ∀ {b l}, K b l → L b l) : Printer p L where
  blank := ⟨a.blank.val,h a.blank.property⟩
  play sup x hx active :=
    let b := a.play sup x hx active
    ⟨b.val,h b.property⟩

end GroupSteiner.Search.Printer
