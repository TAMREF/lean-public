import DirectedSteiner.Ragavan.Statements.Designs
import DirectedSteiner.Ragavan.Lib.Legacy.Statements.Designs
import DirectedSteiner.Ragavan.Lib.BooleanCube.Affine
import DirectedSteiner.Ragavan.Lib.BooleanCube.Designs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Proof of `lem:boolean-cube`. -/

namespace DesignPIR

open Finset Lib.BooleanCube

theorem lem_boolean_cube : Statements.lem_boolean_cube := by
  refine ⟨fun S _ _ => sum_cubeMono_univ, ?_, ?_⟩
  · intro S _ _ V _ _ g
    exact ⟨eq_sum_cubeMono_smul_cubeCoeff g, eq_cubeCoeff_of_eq_sum,
      sum_eq_zero_of_cubeDeg_lt, fun S' _ _ => cubeDeg_affine g⟩
  · intro X _ _ F
    exact ⟨eq_sum_terms F, terms_eq_of_eq_sum_monomial⟩

end DesignPIR
