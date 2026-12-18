import DirectedSteiner.SAT.Laws
import DirectedSteiner.SAT.Rates
import DirectedSteiner.SAT.Identity
import Mathlib.FieldTheory.Finite.GaloisField

/-! Instantiate all algebraic and combinatorial data for each admissible
number of samples. A basis supplies the bits of a field element. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


def tableSize (s : ℕ) := bits s * order s ^ vars s

theorem table_large {s : ℕ} (hs : 0 < s) : 4 ≤ tableSize s := by
  have hl := bits_lower hs
  have hq := order_lower s
  exact ((show 4 ≤ order s by omega).trans
    (Nat.le_self_pow (vars_pos s).ne' _)).trans (Nat.le_mul_of_pos_left _ (by omega))

structure Design (s U : ℕ) where
  K : Type
  fld : Field K
  binary : CharP K 2
  elems : Fintype K
  E : K ≃ (Fin (bits s) → Bit)
  N : Nodes K (degree s) U
  T : Type
  finite : Fintype T
  dec : DecidableEq T
  m : Encoding.Matching (Fintype.card (Index K (vars s) (bits s))) T
  dim : Fintype.card T = Fintype.card (Encoding.Dimensions (tableSize s))

attribute [instance] Design.fld Design.binary Design.elems Design.finite Design.dec

variable {s U : ℕ}

theorem positions {K : Type} [Fintype K] (E : K ≃ (Fin (bits s) → Bit)) :
    Fintype.card (Index K (vars s) (bits s)) = tableSize s := by
  rw [Fintype.card_prod,points,Fintype.card_fin,field_size E,mul_comm]
  rfl

def from_field (K : Type) [Field K] [CharP K 2] [Fintype K]
    (E : K ≃ (Fin (bits s) → Bit)) (hu : 0 < U) (hw : 2*(degree s*U) ≤ order s) :
    Design s U where
  K := K
  fld := inferInstance
  binary := inferInstance
  elems := inferInstance
  E := E
  N := Nodes.build (degree_pos s) hu (by rw [field_size E]; exact hw)
  T := Encoding.Dimensions (Fintype.card (Index K (vars s) (bits s)))
  finite := inferInstance
  dec := inferInstance
  m := Encoding.matching _
  dim := by rw [positions E]

def design (hs : 0 < s) (hu : 0 < U) (hw : 2*(degree s*U) ≤ order s) : Design s U :=
  let K := GaloisField 2 (bits s)
  letI : Fintype K := Fintype.ofFinite _
  let basis := Module.finBasisOfFinrankEq (ZMod 2) K
    (GaloisField.finrank 2 (by have := bits_lower hs; omega : bits s ≠ 0))
  from_field K basis.equivFun.toEquiv hu hw

namespace Design
variable (B : Design s U)

theorem field : Fintype.card B.K = order s := field_size B.E

theorem length : Encoding.length B.T = Encoding.length (Encoding.Dimensions (tableSize s)) := by
  rw [Encoding.length,Encoding.length,Encoding.universe_size,Encoding.universe_size,B.dim]

theorem length_bound (hs : 0 < s) :
    (Encoding.length B.T:ℝ) ≤ two (79*Encoding.rate (tableSize s)) := by
  rw [B.length]
  exact Encoding.length_bound (table_large hs)

include B in
theorem rangeU : 2*(degree s*U) ≤ order s := B.N.fits.trans_eq B.field

end Design
end DirectedSteiner.SAT
