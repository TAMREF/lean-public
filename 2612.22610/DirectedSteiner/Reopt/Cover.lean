import DirectedSteiner.Reopt.Frame
import Mathlib.Tactic.DeriveFintype

/-! The constant-threshold graph. The old branch has one dummy set at each slot. A new branch may choose any set and then reach its incident real terminals. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt


namespace Cover
open Frame
inductive Trunk (I S J : Type)
  | start
  | slot (i : I)
  | paid (i : I) (s : S)
  | leaf (i : I) (s : S) (j : J)
  deriving Fintype

variable {I S U J : Type}

abbrev Target (I U : Type) := (I × U) ⊕ (I × (I × U))
abbrev Public (I U : Type) := Trunk I Unit (I × U)
abbrev Main (I S U : Type) := Trunk I S (I × U)
abbrev End (I : Type) (hit : S → U → Prop) :=
  {p : I × S × I × U // hit p.2.1 p.2.2.2} ⊕ (I × S × I × U)
abbrev Arc (I : Type) (hit : S → U → Prop) :=
  Move (Public I U) (Main I S U) (Target I U) (End I hit)

def prev : Trunk I S J → Option (Trunk I S J)
  | .start => none
  | .slot _ => some .start
  | .paid i _ => some (.slot i)
  | .leaf i s _ => some (.paid i s)

def level : Trunk I S J → ℕ
  | .start => 1
  | .slot _ => 2
  | .paid _ _ => 3
  | .leaf _ _ _ => 4

def map (f : I → S → U) : Trunk I S J → Trunk I U J
  | .start => .start
  | .slot i => .slot i
  | .paid i s => .paid i (f i s)
  | .leaf i s j => .leaf i (f i s) j

def post : Target I U → Public I U
  | .inl j => .leaf j.1 () j
  | .inr (i,j) => .leaf i () j

def select : Trunk I S J → Prop
  | .paid _ _ => True
  | _ => False

variable (I) (hit : S → U → Prop)
def port : End I hit → Main I S U
  | .inl p => .leaf p.val.1 p.val.2.1 p.val.2.2
  | .inr p => .leaf p.1 p.2.1 p.2.2

def label : End I hit → Target I U
  | .inl p => .inl p.val.2.2
  | .inr p => .inr (p.1,p.2.2)

def layout : Frame (Public I U) (Main I S U) (Main I S U) (Target I U) (End I hit) where
  depth := 4
  level := level
  prev := prev
  post := post
  real := fun t => t.isLeft = true
  select := select
  showAt := map (fun _ _ => ())
  source := prev
  dest := id
  port := port I hit
  label := label I hit
  toll i := if i = 2 then 1 else 0

theorem laws [Nonempty I] [Nonempty U] : (layout I hit).Laws where
  last := by intro x; cases x <;> simp [layout,level]
  up := by intro x; cases x <;> rfl
  endpt := by intro t; cases t <;> rfl
  child := by
    let i := Classical.arbitrary I
    let u := Classical.arbitrary U
    intro x
    cases x with
    | start => exact Or.inl ⟨.slot i,rfl⟩
    | slot k => exact Or.inl ⟨.paid k (),rfl⟩
    | paid k s => exact Or.inl ⟨.leaf k s (i,u),rfl⟩
    | leaf k s j => exact Or.inr ⟨.inr (k,j),Bool.false_ne_true,rfl⟩
  entry := by intro x y; cases x <;> cases y <;> simp [layout,prev]
  unary := by intro x y; cases x <;> cases y <;> simp [layout,select,prev]
  privateReal := by rintro (x|x) (y|y) <;> simp [layout,post]
  step := by intro a; cases a <;> rfl
  final := by rintro (b|b) <;> rfl
  aux := by rintro (b|b) <;> simp [layout,port,label,post,map]
  distinct := by
    intro x y
    cases x <;> cases y <;> simp [layout,imageOf,select,prev,map]
    grind
  exits := by
    rintro (⟨⟨i,s,j⟩,_⟩|⟨i,s,j⟩) (⟨⟨k,u,m⟩,_⟩|⟨k,u,m⟩) <;>
      simp [layout,port,label]
    grind

end Cover
end DirectedSteiner.Reopt
