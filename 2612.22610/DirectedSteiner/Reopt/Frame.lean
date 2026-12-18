import DirectedSteiner.Reopt.Change

/-! Two branches. The incoming arc at an internal vertex of the supplied tree is named by that vertex. The last arcs are named by their terminals. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt


structure Frame (X Y A T B : Type) where
  depth : ℕ
  level : X → ℕ
  prev : X → Option X
  post : T → X
  real : T → Prop
  select : X → Prop
  showAt : Y → X
  source : A → Option Y
  dest : A → Y
  port : B → Y
  label : B → T
  toll : ℕ → ℕ

namespace Frame
variable {X Y A T B : Type}

abbrev Point (X Y T : Type) := Option (X ⊕ Y) ⊕ T
abbrev Move (X A T B : Type) := (X ⊕ T) ⊕ (A ⊕ B)
abbrev before (x : Option X) : Point X Y T := .inl (x.map Sum.inl)
abbrev after (y : Option Y) : Point X Y T := .inl (y.map Sum.inr)
abbrev stock (x : X) : Move X A T B := .inl (.inl x)
abbrev close (t : T) : Move X A T B := .inl (.inr t)
abbrev takeArc (a : A) : Move X A T B := .inr (.inl a)
abbrev finish (b : B) : Move X A T B := .inr (.inr b)

variable (R : Frame X Y A T B)
def time (x : Option X) := x.elim 0 R.level
def imageOf (a : A) := R.showAt (R.dest a)

structure Laws : Prop where
  last : ∀ x, R.level x ≤ R.depth
  up : ∀ x, R.level x = R.time (R.prev x)+1
  endpt : ∀ t, R.level (R.post t) = R.depth
  child : ∀ x, (∃ y, R.prev y = some x) ∨ ∃ t, ¬R.real t ∧ R.post t = x
  entry : ∀ x y, R.prev x = none → R.prev y = none → x = y
  unary : ∀ x y, R.select x → R.prev x = R.prev y → x = y
  privateReal : ∀ t u, R.real t → R.real u → R.post t = R.post u → t = u
  step : ∀ a, R.prev (R.imageOf a) = (R.source a).map R.showAt
  final : ∀ b, R.level (R.showAt (R.port b)) = R.depth
  aux : ∀ b, ¬R.real (R.label b) → R.post (R.label b) = R.showAt (R.port b)
  distinct : ∀ a b, R.source a = R.source b → ¬R.select (R.imageOf a) →
    R.imageOf a = R.imageOf b → a = b
  exits : ∀ b c, R.port b = R.port c →
    (R.label b = R.label c ∨ (R.real (R.label b) ∧ R.real (R.label c))) → b = c

def src : Move X A T B → Point X Y T
  | .inl (.inl x) => before (R.prev x)
  | .inl (.inr t) => before (some (R.post t))
  | .inr (.inl a) => after (R.source a)
  | .inr (.inr b) => after (some (R.port b))

def dst : Move X A T B → Point X Y T
  | .inl (.inl x) => before (some x)
  | .inl (.inr t) => .inr t
  | .inr (.inl a) => after (some (R.dest a))
  | .inr (.inr b) => .inr (R.label b)

def project : Move X A T B → Move X A T B
  | .inl e => .inl e
  | .inr (.inl a) => stock (R.imageOf a)
  | .inr (.inr b) => close (R.label b)

def lane : Move X A T B → Option (Move X A T B)
  | .inl (.inl x) => if R.prev x = none then none else some (stock x)
  | .inl (.inr t) => if R.real t then none else some (close t)
  | .inr (.inl a) => if R.select (R.imageOf a) then some (takeArc a) else some (stock (R.imageOf a))
  | .inr (.inr b) => if R.real (R.label b) then none else some (close (R.label b))

def rank : Point X Y T → ℕ
  | .inl x => R.time (x.map (Sum.elim id R.showAt))
  | .inr _ => R.depth+1

def plan : Plan (Point X Y T) (Move X A T B) T where
  root := .inl none
  term := ⟨Sum.inr,Sum.inr_injective⟩
  height := R.depth+1
  rank := R.rank
  src := R.src
  dst := R.dst
  active _ := True
  old := fun e => e.isLeft = true
  project := R.project
  lane := R.lane
  toll := R.toll

@[simp] theorem rank_before (x : Option X) :
    R.rank (before x) = R.time x := by cases x <;> rfl

@[simp] theorem rank_after (y : Option Y) :
    R.rank (after y) = R.time (y.map R.showAt) := by cases y <;> rfl

@[simp] theorem time_some (x : X) : R.time (some x) = R.level x := rfl
@[simp] theorem time_none : R.time none = 0 := rfl

@[simp] theorem before_eq {x z : Option X} :
    before (Y:=Y) (T:=T) x = before z ↔ x = z := by
  cases x <;> cases z <;> simp [before]

@[simp] theorem after_eq {y z : Option Y} :
    after (X:=X) (T:=T) y = after z ↔ y = z := by
  cases y <;> cases z <;> simp [after]

@[simp] theorem cross {x : Option X} {y : Option Y} :
    before (T:=T) x = after y ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp [before,after]

end Frame
end DirectedSteiner.Reopt
