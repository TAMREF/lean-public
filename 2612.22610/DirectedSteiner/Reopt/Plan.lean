import DirectedSteiner.MasterCounting

/-! A layered graph of logical transitions. An output lane is either the immediate exit or a numbered slot on a splitting path. Only the supplied final connections use the immediate entrance at a terminal. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

structure Plan (X A T : Type) where
  root : X
  term : T ↪ X
  height : ℕ
  rank : X → ℕ
  src : A → X
  dst : A → X
  active : A → Prop
  old : A → Prop
  project : A → A
  lane : A → Option A
  toll : ℕ → ℕ

namespace Plan
variable {X A T : Type} (P : Plan X A T)

def cost (e : A) := P.toll (P.rank (P.src e))

inductive Arrive (D : Finset A) : X → Prop where
  | root : Arrive D P.root
  | step {e : A} : Arrive D (P.src e) → e ∈ D → Arrive D (P.dst e)

def Valid (D : Finset A) := ∀ e ∈ D, P.active e
def Spans (D : Finset A) := ∀ t, P.Arrive D (P.term t)

structure Ordered : Prop where
  start : P.rank P.root = 0
  last : ∀ x, P.rank x ≤ P.height
  endpt : ∀ t, P.rank (P.term t) = P.height
  step : ∀ e, P.active e → P.rank (P.dst e) = P.rank (P.src e)+1
  exits : ∀ e f, P.active e → P.active f → P.src e = P.src f → P.lane e = P.lane f → e = f
  final : ∀ e f, P.active e → P.active f → P.old e → P.old f →
    P.rank (P.dst e) = P.height → P.dst e = P.dst f → e = f

structure Coloring : Prop extends P.Ordered where
  maps : ∀ e, P.active e → P.active (P.project e) ∧ P.old (P.project e)
  fixes : ∀ e, P.active e → P.old e → P.project e = e
  level : ∀ e, P.active e → P.rank (P.src (P.project e)) = P.rank (P.src e)
  arrived : ∀ e f, P.active e → P.active f → P.dst e = P.dst f → P.project e = P.project f
  fork : ∀ e f, P.active e → P.active f → P.src e = P.src f →
    P.lane e ≠ none → P.lane f ≠ none → P.project e ≠ P.project f →
    P.src (P.project e) = P.src (P.project f) ∧
    P.lane (P.project e) = P.lane e ∧ P.lane (P.project f) = P.lane f
  separate : ∀ e f, P.active e → P.active f → P.old e → ¬ P.old f →
    (P.src e = P.src f → P.lane e = none) ∧
    (P.dst e = P.dst f → P.rank (P.dst e) = P.height)

structure Lift (D : Finset A) : Prop where
  valid : P.Valid D
  spans : P.Spans D
  fresh : ∀ e ∈ D, ¬P.old e
  inj : ∀ e ∈ D, ∀ f ∈ D, P.project e = P.project f → e = f
  fork : ∀ e ∈ D, ∀ f ∈ D, P.project e ≠ P.project f →
    P.src (P.project e) = P.src (P.project f) →
    P.lane (P.project e) ≠ none → P.lane (P.project f) ≠ none →
    P.src e = P.src f ∧ P.lane e = P.lane (P.project e) ∧ P.lane f = P.lane (P.project f)

variable [Fintype A]

def supplied := univ.filter (fun e => P.active e ∧ P.old e)

@[simp] theorem in_supplied {e : A} : e ∈ P.supplied ↔ P.active e ∧ P.old e := by
  simp [supplied]

theorem valid : P.Valid P.supplied := fun _ h => (P.in_supplied.mp h).1

structure Protected : Prop extends P.Coloring where
  spans : P.Spans P.supplied
  cut : ∀ e ∈ P.supplied, ∃ t, ∀ D, P.Valid D → P.Arrive D (P.term t) →
    ∃ f ∈ D, P.project f = e

def width (_P : Plan X A T) := Fintype.card A
def outward (e : A) := match P.lane e with
  | none => 0
  | some a => Ports.idOf a + 1

def inward (e : A) :=
  if P.old e ∧ P.rank (P.dst e) = P.height then 0 else Ports.idOf e+1

theorem out_le (e : A) : P.outward e ≤ P.width := by
  rw [outward]
  split
  · exact Nat.zero_le _
  · exact Ports.id_lt _

theorem in_le (e : A) : P.inward e ≤ P.width := by
  rw [inward]
  split
  · exact Nat.zero_le _
  · exact Ports.id_lt _

theorem out_zero (e : A) : P.outward e = 0 ↔ P.lane e = none := by
  rw [outward]
  cases P.lane e <;> simp

def slack (_P : Plan X A T) := 2*Fintype.card A+2
def duration (K i : ℕ) := P.slack + K*P.toll i
def len (K : ℕ) (e : A) := P.duration K (P.rank (P.src e))
def base (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => base K i + P.duration K i

theorem room (K : ℕ) (e : A) : P.outward e + P.inward e + 2 ≤ P.len K e := by
  have ha := P.out_le e
  have hb := P.in_le e
  unfold width at ha hb
  unfold len duration slack
  omega

theorem increasing (K : ℕ) : StrictMono (P.base K) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [base,duration,slack]
  omega

end Plan
end DirectedSteiner.Reopt
