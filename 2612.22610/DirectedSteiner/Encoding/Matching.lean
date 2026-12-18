import DirectedSteiner.Encoding.Coordinates
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log

/-! One coordinate block per prime. Their contributions are 0 or 3,
and 0 or 4, respectively. Indices are graphs of functions from [a] to [a]. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


theorem enough (M : ℕ) : ∃ a : ℕ, 2 ≤ a ∧ M ≤ a^a :=
  ⟨M+2,by omega,(show M ≤ M+2 by omega).trans (Nat.le_self_pow (by omega) _)⟩

def base (M : ℕ) := Nat.find (enough M)

theorem base_min (M : ℕ) : 2 ≤ base M := (Nat.find_spec (enough M)).1

theorem room (M : ℕ) : M ≤ base M ^ base M := (Nat.find_spec (enough M)).2

def primePower (p a : ℕ) := p ^ Nat.clog p (Nat.sqrt a+1)

theorem pp_lower {p : ℕ} (hp : 1 < p) (a : ℕ) :
    Nat.sqrt a + 1 ≤ primePower p a := Nat.le_pow_clog hp _

theorem pp_upper {p a : ℕ} (hp : 1 < p) (ha : 0 < a) :
    primePower p a ≤ p*(Nat.sqrt a+1) := by
  have h : 1 < Nat.sqrt a + 1 := Nat.succ_lt_succ (Nat.sqrt_pos.mpr ha)
  have hs := Nat.clog_pos hp h
  have hh := Nat.pow_pred_clog_lt_self p h
  apply le_trans _ (Nat.mul_le_mul_left p hh.le)
  rw [← pow_succ',show (Nat.clog p (Nat.sqrt a+1)).pred+1 = Nat.clog p (Nat.sqrt a+1) from
    Nat.succ_pred_eq_of_pos hs]
  exact le_rfl

theorem plan (a : ℕ) : a < primePower 2 a * primePower 3 a :=
  (Nat.lt_succ_sqrt a).trans_le
    (Nat.mul_le_mul (pp_lower (by decide) a) (pp_lower (by decide) a))

def label (M : ℕ) : Fin M ↪ Index (base M) :=
  let h : M ≤ Fintype.card (Index (base M)) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact room _
  (Fin.castLEEmb h).trans (Fintype.equivFin _).symm.toEmbedding

abbrev Coords (a : ℕ) := Chunk a (primePower 2 a) ⊕ Chunk a (primePower 3 a)

abbrev Address (D : Type) := D → R

def dot {D : Type} [Fintype D] (u v : Address D) := ∑ i, u i * v i

def row {a : ℕ} (x : Index a) : Address (Coords a) :=
  Sum.elim (left _ 3 (graph x)) (left _ 4 (graph x))

def column {a : ℕ} (x : Index a) : Address (Coords a) :=
  Sum.elim (right _ (graph x)) (right _ (graph x))

theorem dot_eq {a : ℕ} (x y : Index a) :
    dot (row x) (column y) =
    (if primePower 2 a ∣ (graph x \ graph y).card then 0 else 3) +
    (if primePower 3 a ∣ (graph x \ graph y).card then 0 else 4) := by
  rw [dot,Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (chunk_product (graph x) (graph y) Nat.prime_two (by decide : (3:R)*(↑(2:ℕ)) = 0)
      (show primePower 2 a = _ from rfl))
    (chunk_product (graph x) (graph y) Nat.prime_three (by decide : (4:R)*(↑(3:ℕ)) = 0)
      (show primePower 3 a = _ from rfl))

theorem diagonal {a : ℕ} (x : Index a) : dot (row x) (column x) = 0 := by simp [dot_eq]

theorem off {a : ℕ} {x y : Index a} (h : x ≠ y) :
    dot (row x) (column y) ∈ ({1,3,4}:Finset R) := by
  obtain ⟨hp,hl⟩ := diff_range h
  have hc : Nat.Coprime (primePower 2 a) (primePower 3 a) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  rw [dot_eq]
  split <;> split
  · rename_i h₂ h₃
    exact ((hl.trans_lt (plan a)).not_ge
      (Nat.le_of_dvd hp (hc.mul_dvd_of_dvd_of_dvd h₂ h₃))).elim
  all_goals decide

structure Matching (M : ℕ) (D : Type) [Fintype D] where
  u : Fin M → Address D
  v : Fin M → Address D
  same : ∀ i, dot (u i) (v i) = 0
  other : ∀ i j, i ≠ j → dot (u i) (v j) ∈ ({1,3,4}:Finset R)

abbrev Dimensions (M : ℕ) := Coords (base M)

def matching (M : ℕ) : Matching M (Dimensions M) where
  u i := row (label M i)
  v i := column (label M i)
  same _ := diagonal _
  other _ _ h := off ((label M).injective.ne h)

end DirectedSteiner.Encoding
