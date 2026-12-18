import DirectedSteiner.Rounding.Bundle

/-! The syntax fixes a cost-independent finite linear system. Each occurrence has its own address. The projected loads are the summed leaf flows. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type}

structure Row (V : Type) where
  cap : ℝ
  mass : V → ℝ
  flow : Vector V

namespace Row

def blank (V : Type) : Row V := ⟨0,0,0⟩
def both (u : ℝ) (a b : Row V) : Row V := ⟨u,a.mass+b.mass,a.flow+b.flow⟩

structure Bounds (r : Row V) : Prop where
  lo : 0 ≤ r.cap
  hi : r.cap ≤ 1
  mass : ∀ t, 0 ≤ r.mass t ∧ r.mass t ≤ r.cap

theorem zero_bounds (V : Type) : (blank V).Bounds :=
  ⟨le_rfl,zero_le_one,fun _ => ⟨le_rfl,le_rfl⟩⟩

theorem add_zero (V : Type) : both 0 (blank V) (blank V) = blank V := by
  simp [both,blank]

end Row

abbrev Point (V : Type) := List Bool → Row V

def left (p : Point V) : Point V := fun a => p (false::a)
def right (p : Point V) : Point V := fun a => p (true::a)
def emptyPoint (V : Type) : Point V := fun _ => Row.blank V

def combine (u : ℝ) (p q : Point V) : Point V
  | [] => Row.both u (p []) (q [])
  | false::a => p a
  | true::a => q a

inductive System (V : Type) where
  | dead
  | edge (v w : V)
  | choice (a b : System V)
  | joint (a b : System V)

namespace System

def size : System V → ℕ
  | dead | edge _ _ => 1
  | choice a b | joint a b => a.size+b.size+1

def Valid (G : Net V) : System V → Point V → Prop
  | dead,p => p [] = Row.blank V
  | edge v w,p => (p []).Bounds ∧ (∀ t, t ≠ w → (p []).mass t = 0) ∧
      G.Flow v w (p []).cap (p []).flow
  | choice a b,p => a.Valid G (left p) ∧ b.Valid G (right p) ∧ (p []).Bounds ∧
      p [] = Row.both ((left p []).cap + (right p []).cap) (left p []) (right p [])
  | joint a b,p => a.Valid G (left p) ∧ b.Valid G (right p) ∧ (p []).Bounds ∧
      (left p []).cap = (p []).cap ∧ (right p []).cap = (p []).cap ∧
      p [] = Row.both (p []).cap (left p []) (right p [])

theorem bounds {G : Net V} {E : System V} {p : Point V} (hp : E.Valid G p) :
    (p []).Bounds := by
  cases E with
  | dead => rw [Valid] at hp; rw [hp]; exact Row.zero_bounds _
  | edge => exact hp.1
  | choice => exact hp.2.2.1
  | joint => exact hp.2.2.1

theorem zero (E : System V) (G : Net V) : E.Valid G (emptyPoint V) := by
  induction E with
  | dead => exact rfl
  | edge => exact ⟨Row.zero_bounds _,fun _ _ => rfl,Net.zero_flow ..⟩
  | choice a b ih jh =>
    refine ⟨ih,jh,Row.zero_bounds _,?_⟩
    change Row.blank V = Row.both (0+0) (Row.blank V) (Row.blank V)
    rw [add_zero,Row.add_zero]
  | joint a b ih jh =>
    exact ⟨ih,jh,Row.zero_bounds _,rfl,rfl,(Row.add_zero V).symm⟩

end System
end DirectedSteiner.Rounding.Endpoint
