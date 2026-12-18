import DirectedSteiner.Rounding.Repair

/-! Endpoint sequences, stored with the newest endpoint first. Every length-i layer has exactly n^i indices. Unreachable steps will carry zero capacity. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type}

def atEnd (r : V) : List V → V
  | [] => r
  | v::_ => v

def fromEnd (r : V) (w : List V) := atEnd r w.tail

def extend (p : List V × V) := p.2 :: p.1

theorem extend_inj : Function.Injective (extend (V:=V)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [extend,List.cons.injEq] at h
  exact Prod.ext h.2 h.1

variable [Fintype V]

def words (V : Type) [Fintype V] : ℕ → Finset (List V)
  | 0 => {[]}
  | i+1 => ((words V i) ×ˢ (univ : Finset V)).image extend

theorem in_words {w : List V} {i : ℕ} : w ∈ words V i ↔ w.length = i := by
  induction i generalizing w with
  | zero => simp [words]
  | succ i ih =>
    cases w with
    | nil => simp [words,extend]
    | cons a l => simp [words,extend,ih]

theorem num_words (i : ℕ) : (words V i).card = Fintype.card V ^ i := by
  induction i with
  | zero => simp [words]
  | succ i ih =>
    rw [words,card_image_of_injective _ extend_inj,card_product,ih,card_univ,pow_succ]

theorem layers (j : ℕ) [Nonempty V] :
    ∑ i ∈ range (j+1), (words V i).card ≤ (j+1)*Fintype.card V ^ j := by
  calc
    _ ≤ ∑ _i ∈ range (j+1), Fintype.card V ^ j := by
      refine sum_le_sum (fun i hi => ?_)
      rw [num_words]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp

theorem sum_layer {R : Type} [AddCommMonoid R] (i : ℕ) (f : List V → R) :
    ∑ w ∈ words V (i+1), f w = ∑ p ∈ words V i, ∑ v : V, f (v::p) := by
  rw [words,sum_image (extend_inj.injOn),sum_product]
  rfl

end DirectedSteiner.Rounding
