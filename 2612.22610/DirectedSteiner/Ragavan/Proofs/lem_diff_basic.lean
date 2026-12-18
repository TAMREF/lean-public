import DirectedSteiner.Ragavan.Statements.Designs
import DirectedSteiner.Ragavan.Lib.Legacy.Statements.Designs
import DirectedSteiner.Ragavan.Lib.DiffBasic.Monomials
import DirectedSteiner.Ragavan.Lib.DiffBasic.Renaming

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Proof of `lem:diff-basic` (paper, “Designs and the difference operator”). -/

namespace DesignPIR

open Lib.DiffBasic

theorem lem_diff_basic : Statements.lem_diff_basic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ _ a S
    exact diff_monomial a S
  · intro X Y _ _ _ _ φ hφ F
    exact diff_rename hφ F
  · intro X Y _ _ _ _ φ hφ F
    exact terms_rename hφ F
  · intro X Y _ _ _ _ e F
    exact isDesign_rename_iff e F

end DesignPIR
