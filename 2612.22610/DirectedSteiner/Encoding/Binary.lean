import DirectedSteiner.Encoding.Matching

/-! The basis (1,ω) of the quadratic extension. Multiplication by ω
sends (a,b) to (b,a+b). All scalar identities are finite calculations
over the two binary coordinates. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


abbrev Bit := Clique.Bit
abbrev F4 := Bit × Bit

def omega4 : F4 →+ F4 where
  toFun a := (a.2,a.1+a.2)
  map_zero' := by decide
  map_add' := by rintro ⟨a,b⟩ ⟨c,d⟩; simp; ac_rfl

def rotate (r : R) (a : F4) : F4 :=
  match r.val % 3 with
  | 0 => a
  | 1 => omega4 a
  | _ => omega4 (omega4 a)

def parity : R →+* Bit := ZMod.castHom (by decide : 2 ∣ 6) _

theorem turn : ∀ r : R, ∀ a : F4, rotate (r+4) a = omega4 (rotate r a) := by decide

theorem inverse : ∀ r : R, ∀ a : F4, rotate (-r) (rotate r a) = a := by decide

theorem linear : ∀ r : R, ∀ a b : F4, rotate r (a+b) = rotate r a + rotate r b := by decide

theorem scalar : ∀ r : R, ∀ a : F4, omega4 (rotate r a) + rotate r a = rotate (r+2) a := by
  decide

theorem twice : ∀ x : F4, x+x = 0 := by decide

theorem cancel {s : R} (hs : s ∈ ({1,3,4}:Finset R)) (r : R) (a : F4) :
    omega4 ((1+parity s) • rotate r a) + (1+parity s) • rotate (r+s) a = 0 := by
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · rw [show (1:Bit)+parity 1 = 0 from by decide,zero_smul,zero_smul,map_zero,zero_add]
  · rw [show (1:Bit)+parity 3 = 0 from by decide,zero_smul,zero_smul,map_zero,zero_add]
  · rw [show (1:Bit)+parity 4 = 1 from by decide,one_smul,one_smul,turn,twice]

end DirectedSteiner.Encoding
