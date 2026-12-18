import DirectedSteiner.Tradeoff.Tapes
import DirectedSteiner.Tradeoff.Envelope
import DirectedSteiner.Approximation

/-! Interface to a uniform approximation algorithm. The two input bounds
are separate, and the approximation may return anything on a failed tape. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open SAT

variable {X T : Type} [Fintype X] [Fintype T]

structure UnitInstance (G : Layered X T) : Prop where
  degree : ∀ x, G.degree x ≤ 3
  unit : ∀ A, G.cost A = A.card
  feasible : G.Spans G.arcs
  terminal : 0 < Fintype.card T

structure Run (B : Bounds) (G : Layered X T) where
  Tape : Type
  finite : Fintype Tape
  nonempty : Nonempty Tape
  output : Tape → Finset (X × X)
  steps : Tape → ℕ
  worst : ∀ w, (steps w:ℝ) ≤ two (B.tau (Fintype.card X) (Fintype.card T))
  good : Often (fun w => G.Approx (B.ratio (Fintype.card X) (Fintype.card T)) (output w))

attribute [instance] Run.finite Run.nonempty

structure Algorithm (B : Bounds) where
  operate : ∀ {V C : Type} [Fintype V] [Fintype C] (G : Layered V C),
    UnitInstance G → Run B G

variable {B : Bounds} {G : Layered X T}

def Algorithm.Deterministic (A : Algorithm B) :=
  ∀ {V C : Type} [Fintype V] [Fintype C] (H : Layered V C) (h : UnitInstance H),
    Subsingleton (A.operate H h).Tape

def elapsed (timeout : Option ℕ) (steps : ℕ) := match timeout with
  | none => steps
  | some t => min t steps

theorem elapsed_le (timeout : Option ℕ) (steps : ℕ) : elapsed timeout steps ≤ steps := by
  cases timeout
  · exact le_rfl
  · exact min_le_right _ _

namespace Run
variable (R : Run B G)

def inspect (test : Finset (X × X) → Prop) (work : ℕ) (cut : Option ℕ) : Decision where
  Tape := R.Tape
  finite := R.finite
  nonempty := R.nonempty
  accept w := elapsed cut (R.steps w) = R.steps w ∧
    G.Valid (R.output w) ∧ G.Spans (R.output w) ∧ test (R.output w)
  steps w := work + (Fintype.card X)^6 + elapsed cut (R.steps w)

variable {s : ℕ} {F : Formula s} {test : Finset (X × X) → Prop} {work : ℕ} {cut : Option ℕ}

theorem sound (hs : ∀ Y, test Y → F.Sat) :
    (R.inspect test work cut).Sound F := fun w h => hs (R.output w) h.2.2.2

theorem correct (hs : ∀ Y, test Y → F.Sat)
    (hc : ∀ Y, G.Approx (B.ratio (Fintype.card X) (Fintype.card T)) Y → F.Sat → test Y)
    (ht : ∀ t, cut = some t → two (B.tau (Fintype.card X) (Fintype.card T)) ≤ t) :
    (R.inspect test work cut).Correct F := by
  refine ⟨R.sound hs,fun hf => ?_⟩
  apply R.good.mono
  intro w hw
  refine ⟨?_,hw.1,hw.2.1,hc _ hw hf⟩
  cases cut with
  | none => rfl
  | some t => exact min_eq_right (Nat.cast_le.mp ((R.worst w).trans (ht t rfl)))

theorem limited {t : ℕ} (w : (R.inspect test work (some t)).Tape) :
    (R.inspect test work (some t)).steps w ≤ work + (Fintype.card X)^6 + t :=
  Nat.add_le_add_left (min_le_left _ _) _

theorem full (w : (R.inspect test work none).Tape) :
    ((R.inspect test work none).steps w:ℝ) ≤
      work + (Fintype.card X:ℝ)^6 + two (B.tau (Fintype.card X) (Fintype.card T)) := by
  change (↑(work + (Fintype.card X)^6 + R.steps w:ℕ):ℝ) ≤ _
  push_cast
  exact add_le_add le_rfl (R.worst w)

end Run
end DirectedSteiner.Tradeoff
