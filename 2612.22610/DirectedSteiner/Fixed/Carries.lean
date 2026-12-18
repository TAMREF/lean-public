import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Appendix D. The invariant at digit j is that the unprocessed high
parts plus the incoming carry sum to the unprocessed target. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Integer

variable {p b m q : ℕ} (x : Fin p → ℕ) (t : ℕ)

def digit (b n j : ℕ) := (n / b^j) % b
def col (b j : ℕ) := ∑ i, digit b (x i) j
def high (b j : ℕ) := ∑ i, x i / b^j

theorem split (b n j : ℕ) : n / b^j = digit b n j + b*(n/b^(j+1)) := by
  rw [digit,pow_succ,← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

theorem split_high (b j : ℕ) : high x b j = col x b j + b*high x b (j+1) := by
  rw [high,col,high,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => split _ _ _

def carry (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (col x b j + carry b j) / b

theorem col_lt (hb : 0 < b) {u : ℕ} (hu : u < p) (j : ℕ) :
    col x b j + u < p*b := by
  have h : col x b j ≤ p*(b-1) := by
    exact (sum_le_sum (s:=univ) (g:=fun _ => b-1) (fun i _ =>
      Nat.le_sub_one_of_lt (Nat.mod_lt (x i / b^j) hb))).trans_eq (by simp)
  rw [Nat.mul_sub,mul_one] at h
  have := Nat.le_mul_of_pos_right p hb
  omega

theorem carry_lt (hp : 0 < p) (hb : 0 < b) (j : ℕ) : carry x b j < p := by
  induction j with
  | zero => exact hp
  | succ j ih => exact (Nat.div_lt_iff_lt_mul hb).mpr (col_lt x hb ih j)

theorem step (hb : 0 < b) {j : ℕ} (h : high x b j + carry x b j = t/b^j) :
    high x b (j+1) + carry x b (j+1) = t/b^(j+1) ∧
    col x b j + carry x b j = digit b t j + b * carry x b (j+1) := by
  have e : t/b^j = (col x b j + carry x b j) + b*high x b (j+1) := by
    rw [split_high x b j] at h
    omega
  constructor
  · rw [pow_succ,← Nat.div_div_eq_div_mul,e,Nat.add_mul_div_left _ _ hb,carry,add_comm]
  · rw [digit,e,Nat.add_mul_mod_self_left,carry,Nat.mod_add_div]

theorem forward (hb : 0 < b) (hs : ∑ i, x i = t) (j : ℕ) :
    high x b j + carry x b j = t/b^j := by
  induction j with
  | zero => simpa [high,carry] using hs
  | succ j ih => exact (step x t hb ih).1

abbrev Trial (p m : ℕ) := Fin (m-1) → Fin p

def value (a : Trial p m) (j : ℕ) :=
  if h : 0 < j ∧ j < m then (a ⟨j-1,by omega⟩).val else 0

theorem value_lt (hp : 0 < p) (a : Trial p m) (j : ℕ) : value a j < p := by
  unfold value
  split
  · exact Fin.isLt _
  exact hp

def equations (b : ℕ) (a : Trial p m) :=
  ∀ j < m, col x b j + value a j = digit b t j + b * value a (j+1)

theorem carry_iff (hp : 0 < p) (hb : 0 < b)
    (hx : ∀ i, x i < b^m) (ht : t < b^m) :
    (∑ i, x i) = t ↔ ∃ a : Trial p m, equations x t b a := by
  have hi : high x b m = 0 := sum_eq_zero fun i _ => Nat.div_eq_of_lt (hx i)
  have hm := Nat.div_eq_of_lt ht
  constructor
  · intro hs
    let a : Trial p m := fun i => ⟨carry x b (i.val+1),carry_lt x hp hb _⟩
    have hw : carry x b m = 0 := by
      have hh := forward x t hb hs m
      omega
    have eq (j : ℕ) (hj : j ≤ m) : value a j = carry x b j := by
      unfold value
      split
      · dsimp [a]
        rw [Nat.sub_add_cancel (by omega)]
      · rcases (show j = 0 ∨ j = m by omega) with rfl|rfl
        · rfl
        · exact hw.symm
    exact ⟨a,fun j hj => by
      rw [eq j hj.le,eq _ hj]
      exact (step x t hb (forward x t hb hs j)).2⟩
  · rintro ⟨a,ha⟩
    have h (j : ℕ) (hj : j ≤ m) : high x b j + value a j = t/b^j := by
      induction hj using Nat.decreasingInduction with
      | self => simp [hi,hm,value]
      | of_succ j hj ih =>
        rw [split_high,split b t]
        have ht' := ha j hj
        rw [← ih,mul_add]
        omega
    simpa [high,value] using h 0 (Nat.zero_le _)

theorem field_iff (hp : 0 < p) (hb : 0 < b) (hq : 4*p*b < q) (a : Trial p m) :
    equations x t b a ↔ ∀ j : Fin m, ((col x b j + value a j : ℕ) : ZMod q) =
      ((digit b t j + b * value a (j.val+1) : ℕ) : ZMod q) := by
  constructor
  · exact fun h j => congrArg (Nat.cast (R:=ZMod q)) (h _ j.isLt)
  · intro h j hj
    have hq' : p*b < q := by rw [mul_assoc] at hq; omega
    have h₁ := (col_lt x hb (value_lt hp a j) j).trans hq'
    have h₂ : digit b t j + b*value a (j+1) < q := by
      have ht : digit b t j < b := Nat.mod_lt _ hb
      have hv := Nat.mul_le_mul_left b (value_lt hp a (j+1))
      rw [Nat.mul_succ,mul_comm b p] at hv
      omega
    have he := congrArg ZMod.val (h ⟨j,hj⟩)
    exact (ZMod.val_natCast_of_lt h₁).symm.trans (he.trans (ZMod.val_natCast_of_lt h₂))

theorem prime (hp : 0 < p) (hb : 0 < b) : ∃ q, Nat.Prime q ∧ 4*p*b < q ∧ q ≤ 8*p*b := by
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (4*p*b) (by positivity)
  exact ⟨q,hq,h₁,h₂.trans_eq (by ring)⟩

end DirectedSteiner.Fixed.Integer
