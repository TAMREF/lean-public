import DirectedSteiner.Counting.Graph

/-!
# Section 8.1

The choice type may depend on the stage and may be empty. A test
selects a finite set of responses. Public maps are functions of the
encoding alone. Only the witness predicate and flags inspect the choices.
-/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner

abbrev History {h : ℕ} (V : Fin h → Type) := (i : Fin h) → V i
abbrev Terminal (h : ℕ) (W C : Type) := C × (Fin h → W)

structure Protocol {h : ℕ} (V : Fin h → Type) (Z W C B : Type) where
  codes : (i : Fin h) → V i → Finset Z
  answers : C → Finset B
  read : C → B → Fin h → Z → W
  witness : History V → Prop
  flag : C → B → History V → Option (Fin h)

namespace Protocol
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

def restrictTo (z : Fin h → Z) (n : ℕ) (hn : n ≤ h) : Fin n → Z :=
  fun j => z (j.castLE hn)

abbrev Key (i : Fin h) (Z W : Type) := (Fin i.val → Z → W) × (Z → W)

variable (P : Protocol V Z W C B)

def key (c : C) (i : Fin h) (b : B) : Key i Z W :=
  (restrictTo (P.read c b) _ i.isLt.le, P.read c b i)

def bad (v : History V) (c : C) (i : Fin h) :=
  (P.answers c).filter (fun b => P.flag c b v = some i)

def keys (v : History V) (c : C) (i : Fin h) := (P.bad v c i).image (P.key c i)

def clear (v : History V) (c : C) :=
  (P.answers c).filter (fun b => P.flag c b v = none)

def output (c : C) (b : B) (z : Fin h → Z) := fun i => P.read c b i (z i)

def Covers (v : History V) (c : C) (b : B) :=
  ∀ i, Set.BijOn (P.read c b i) (P.codes i (v i)) Set.univ

def Compatible (v : History V) (z : Fin h → Z) := ∀ i, z i ∈ P.codes i (v i)

def Agrees (v w : History V) (i : Fin h) := ∀ j ≤ i, v j = w j

variable [Fintype W] [Fintype C]

def mass (v : History V) (c : C) (i : Fin h) : ℝ :=
  ∑ p ∈ P.keys v c i, (((P.codes i (v i)).image p.2).card : ℝ)

/-- The local hypotheses, with the two error parameters kept separate.
The inequalities are multiplied through by the alphabet and test sizes. -/
structure Laws (η₀ η₁ : ℝ) : Prop where
  stages : 0 < h
  branching : 2 ≤ Fintype.card W
  nonnegative₀ : 0 ≤ η₀
  nonnegative₁ : 0 ≤ η₁
  size : ∀ i a, (P.codes i a).card = Fintype.card W
  truthful : ∀ v, P.witness v → ∀ c, ∃ b ∈ P.answers c, P.Covers v c b
  local_flag : ∀ c b, b ∈ P.answers c → ∀ v w i, Agrees v w i →
    P.flag c b v = some i → P.flag c b w = some i
  unflagged : ∀ v, ¬ P.witness v →
    (∑ c, ((P.clear v c).card : ℝ)) ≤ (Fintype.card C:ℝ) * η₀
  flagged : ∀ v c i, P.mass v c i ≤ η₁ * Fintype.card W

def normalizer (h : ℕ) (W : Type) [Fintype W] := Fintype.card W ^ (h-1)

def threshold (h : ℕ) (W C : Type) [Fintype W] [Fintype C] (η₀ η₁ : ℝ) :=
  max (1 / (Fintype.card (Terminal h W C) : ℝ)) (η₀ + η₁)

theorem count_terminals : Fintype.card (Terminal h W C) =
    Fintype.card C * Fintype.card W ^ h := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

variable {P} {η₀ η₁ : ℝ}

theorem Laws.pos (H : P.Laws η₀ η₁) : 0 < Fintype.card W :=
  lt_of_lt_of_le (by decide) H.branching

theorem Laws.positive (H : P.Laws η₀ η₁) : 0 < normalizer h W :=
  pow_pos H.pos _

theorem Laws.expand (H : P.Laws η₀ η₁) :
    Fintype.card W ^ h = Fintype.card W * normalizer h W := by
  rw [normalizer,← pow_succ',Nat.sub_add_cancel H.stages]

theorem Laws.terminals [Nonempty C] (H : P.Laws η₀ η₁) :
    0 < Fintype.card (Terminal h W C) := by
  rw [count_terminals]
  exact Nat.mul_pos Fintype.card_pos (pow_pos H.pos _)

theorem Laws.threshold_pos [Nonempty C] (H : P.Laws η₀ η₁) :
    0 < threshold h W C η₀ η₁ :=
  lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr H.terminals)) (le_max_left ..)

theorem threshold_le {δ : ℝ} (hd : 1 / (Fintype.card (Terminal h W C):ℝ) ≤ δ) :
    threshold h W C δ δ ≤ 2*δ := by
  rw [threshold,two_mul]
  exact max_le (hd.trans (le_add_of_nonneg_right ((by positivity : (0:ℝ) ≤
    1 / (Fintype.card (Terminal h W C):ℝ)).trans hd))) le_rfl

end Protocol
end DirectedSteiner
