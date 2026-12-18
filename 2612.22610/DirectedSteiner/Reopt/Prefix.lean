import DirectedSteiner.Reopt.Tracks

/-! Output prefixes form the supplied tree. A nonempty prefix has the decision at its immediate prefix as parent. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}

variable [Fintype C] (P)

def level : Given P → ℕ
  | .state s => 2*s.1.val+1
  | .pay d => 2*d.1.val+2
  | .port _ => 2*h+2

def back (j : Fin (h+1)) : (Fin j.val → W) → Option (Given P) :=
  Fin.cases (motive:=fun k => (Fin k.val → W) → Option (Given P))
    (fun _ => none) (fun i x => some (.pay ⟨i,Fin.init (α:=fun _ => W) x⟩)) j

@[simp] theorem back_zero (x : Fin 0 → W) : back P 0 x = none := rfl
@[simp] theorem back_succ (i : Fin h) (x : Fin (i.val+1) → W) :
    back P i.succ x = some (.pay ⟨i,Fin.init (α:=fun _ => W) x⟩) := by
  unfold back; rw [Fin.cases_succ]

def prev : Given P → Option (Given P)
  | .state ⟨j,x⟩ => back P j x
  | .pay ⟨i,x⟩ => some (.state ⟨i.castSucc,x⟩)
  | .port (t,_) => some (.state ⟨Fin.last h,t⟩)

def post : Ends P → Given P
  | .inl (c,t) => .port (t,assign P c)
  | .inr j => .port j

def unary : Given P → Prop
  | .pay _ => True
  | _ => False

def toll (h : ℕ) (W : Type) [Fintype W] : ℕ → ℕ
  | 0 => 0
  | j+1 => price h W j

variable {P}
def layout [Fintype W] (U : Reader P) :
    Frame (Given P) (Actual P) (Route P) (Ends P) (Last P) where
  depth := 2*h+2
  level := level P
  prev := prev P
  post := post P
  real := fun t => t.isLeft = true
  select := unary P
  showAt := showAt U
  source := source
  dest := dest
  port := port
  label := label U
  toll := toll h W

theorem prev_none {x : Given P} (hn : prev P x = none) :
    x = .state ⟨0,Fin.elim0⟩ := by
  rcases x with ⟨j,x⟩|d|p
  · induction j using Fin.cases with
    | zero => rw [show x = Fin.elim0 from funext fun i => Fin.elim0 i]
    | succ i => simp [prev] at hn
  · contradiction
  · contradiction

theorem single {x y : Given P} (hp : unary P x) (he : prev P x = prev P y) :
    x = y := by
  rcases x with x|⟨i,x⟩|x
  · exact hp.elim
  case port => exact hp.elim
  rcases y with ⟨j,y⟩|⟨j,y⟩|⟨t,k⟩
  · induction j using Fin.cases with
    | zero => contradiction
    | succ j => simp only [prev,back_succ] at he; cases Option.some.inj he
  · have hij := Fin.castSucc_injective _ (Sigma.mk.inj
      (Stage.state.inj (Option.some.inj he))).1
    subst j
    simpa [prev] using he
  · have hij := (Sigma.mk.inj (Stage.state.inj (Option.some.inj he))).1
    have hh : i.val = h := congrArg Fin.val hij
    omega

theorem child [Nonempty W] (x : Given P) :
    (∃ y, prev P y = some x) ∨ ∃ t, t.isLeft ≠ true ∧ post P t = x := by
  rcases x with ⟨j,x⟩|⟨i,x⟩|p
  · left
    induction j using Fin.lastCases with
    | last => exact ⟨.port (x,firstPort P),rfl⟩
    | cast i => exact ⟨.pay ⟨i,x⟩,rfl⟩
  · left
    refine ⟨.state ⟨i.succ, Fin.snoc (α:=fun _ => W) x (Classical.arbitrary W)⟩,?_⟩
    simp [prev]
  · exact Or.inr ⟨.inr p,Bool.false_ne_true,rfl⟩

end Exact
end DirectedSteiner.Reopt
