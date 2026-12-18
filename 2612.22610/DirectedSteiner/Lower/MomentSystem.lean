import DirectedSteiner.Lower.FlowSystem

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Flow

abbrev Mono (V : Type) (d : ℕ) := {A : Finset V // A.card ≤ d}
abbrev Moments (X T : Type) := Finset (Var X T) → ℝ
abbrev SAIndex (X T : Type) (d : ℕ) :=
  Row X T × Mono (Var X T) d × Mono (Var X T) d
abbrev SOSIndex (X T : Type) (d : ℕ) := Mono (Var X T) d × Row X T

variable {X T : Type} [Fintype X] (G : Layered X T)

def positive (y : Moments X T) (A : Finset (Var X T)) : Option (Var X T) → ℝ
  | none => y A
  | some v => y (insert v A)

def literal (y : Moments X T) (A B : Finset (Var X T)) (v : Option (Var X T)) :=
  ∑ C ∈ B.powerset, (-1:ℝ)^C.card * positive y (A ∪ C) v

def sherali (d : ℕ) (y : Moments X T) (i : SAIndex X T d) :=
  if i.2.1.val.card + i.2.2.val.card ≤ d then
    affine G (literal y i.2.1.val i.2.2.val) i.1
  else 0

def localizer (d : ℕ) (y : Moments X T) (r : Row X T) :
    Mat (Mono (Var X T) d) :=
  Matrix.of fun A B => affine G (positive y (A.val ∪ B.val)) r

def lasserre (d : ℕ) (y : Moments X T) : Mat (SOSIndex X T d) :=
  blockDiagonal (localizer G d y)

variable [Fintype T]

def SA (d : ℕ) (y : Moments X T) := y ∅ = 1 ∧ 0 ≤ sherali G d y

def SOS (d : ℕ) (y : Moments X T) := y ∅ = 1 ∧ (lasserre G d y).PosSemidef

def Eval (a : Var X T → Bool) (A : Finset (Var X T)) :=
  ∏ v ∈ A, point a (some v)

def mixed (y : Moments X T) (t : T) (A B : Arcs X) :=
  y ((A.image fun e => (none,e)) ∪ (B.image fun e => (some t,e)))

def bill (y : Moments X T) (w : X × X → ℝ) :=
  ∑ e ∈ G.arcs, w e * y {(none,e)}

def gap (P : Moments X T → Prop) (M : ℕ) (ρ : ℝ) :=
  ∀ w : X × X → ℝ, (∀ e, ∃ j : ℕ, j ≤ M ∧ w e = j) →
  ∀ y, P y → ∀ q : ℝ, (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) →
    q ≤ ρ * bill G y w

end DirectedSteiner.Lower.Flow
