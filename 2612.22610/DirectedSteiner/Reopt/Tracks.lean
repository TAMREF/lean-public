import DirectedSteiner.Reopt.Frame
import Mathlib.Tactic.DeriveFintype

/-! An internal vertex names a prefix, a decision about that prefix, or a final port. Only the new branch stores the actual choice in a decision. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}

structure Reader (P : Protocol V Z W C B) where
  read : Fin h → Z → W
  bij : ∀ i v, Set.BijOn (read i) (P.codes i v) Set.univ

inductive Stage (H D J : Type)
  | state (s : H)
  | pay (d : D)
  | port (p : J)
  deriving Fintype

inductive StepIn (D Q J : Type)
  | start
  | pay (d : D)
  | code (q : Q)
  | port (p : J)
  deriving Fintype

abbrev Initial (h : ℕ) (W : Type) := Σ i : Fin h, Fin i.val → W
abbrev Reply (P : Protocol V Z W C B) := Σ c, {b // b ∈ P.answers c}
abbrev Allowed (P : Protocol V Z W C B) := Σ d : Decision V Z, {z // z ∈ P.codes d.1 d.2.2}

variable (P) [Fintype C]

def ports := max 1 (max (Fintype.card C) (Fintype.card (Reply P)))

theorem port_count : ports P = max 1 (max (Fintype.card C) (∑ c, (P.answers c).card)) := by
  simp [ports,Reply,Fintype.card_sigma]

def assign : C ↪ Fin (ports P) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact le_trans (le_max_left ..) (le_max_right ..))).some

def number : Reply P ↪ Fin (ports P) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact le_trans (le_max_right ..) (le_max_right ..))).some

def firstPort : Fin (ports P) := ⟨0,show 1 ≤ ports P from le_max_left ..⟩
abbrev Port (Y : Type) := (Fin h → Y) × Fin (ports P)
abbrev Given := Stage (State h W) (Initial h W) (Port P W)
abbrev Actual := Stage (State h Z) (Decision V Z) (Port P Z)
abbrev Route := StepIn (Decision V Z) (Allowed P) (Port P Z)
abbrev Last := ((Fin h → Z) × Reply P) ⊕ Port P Z
abbrev Ends := Terminal h W C ⊕ Port P W
abbrev EdgeID := Move (Given P) (Route P) (Ends P) (Last P)

theorem terminals [Fintype W] : Fintype.card (Ends P) =
    Fintype.card W ^ h * (Fintype.card C + ports P) := by
  simp only [Ends,Port,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  ring

variable {P} (U : Reader P)

def readPrefix {n : ℕ} (hn : n ≤ h) (x : Fin n → Z) : Fin n → W :=
  fun j => U.read (j.castLE hn) (x j)

def view (z : Fin h → Z) := readPrefix U le_rfl z

def showAt : Actual P → Given P
  | .state ⟨j,x⟩ => .state ⟨j,readPrefix U (Nat.le_of_lt_succ j.isLt) x⟩
  | .pay ⟨i,x,_⟩ => .pay ⟨i,readPrefix U i.isLt.le x⟩
  | .port (z,j) => .port (view U z,j)

def source : Route P → Option (Actual P)
  | .start => none
  | .pay d => some (.state ⟨d.1.castSucc,d.2.1⟩)
  | .code q => some (.pay q.1)
  | .port p => some (.state ⟨Fin.last h,p.1⟩)

def dest : Route P → Actual P
  | .start => .state ⟨0,Fin.elim0⟩
  | .pay d => .pay d
  | .code ⟨d,a⟩ => .state ⟨d.1.succ,Fin.snoc (α:=fun _ => Z) d.2.1 a.val⟩
  | .port p => .port p

def port : Last P → Actual P
  | .inl (z,r) => .port (z,number P r)
  | .inr p => .port p

def label : Last P → Ends P
  | .inl (z,r) => .inl (r.1,P.output r.1 r.2.val z)
  | .inr (z,j) => .inr (view U z,j)

end Exact
end DirectedSteiner.Reopt
