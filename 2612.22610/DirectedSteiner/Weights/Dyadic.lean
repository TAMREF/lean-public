import DirectedSteiner.Rounding.Spend
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log

/-! Round internal capacities up to the next dyadic value. Zeros remain zero and leaves keep their exact shares. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

def exponent (x : ℝ) := Nat.log 2 ⌊1/x⌋₊
def dyadic (x : ℝ) := if 0 < x then discount (exponent x) else 0

@[simp] theorem dyadic_one : dyadic 1 = 1 := by simp [dyadic,discount,exponent]
@[simp] theorem dyadic_zero : dyadic 0 = 0 := by simp [dyadic]

theorem dyadic_mono : Monotone dyadic := by
  intro x y h
  by_cases hx : 0 < x
  · rw [dyadic,dyadic,ite_eq_left hx,ite_eq_left (hx.trans_le h)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (Nat.log_mono_right (Nat.floor_mono (one_div_le_one_div_of_le hx h))))
  · rw [dyadic,ite_eq_right hx,dyadic]; split
    · exact (discount_pos _).le
    · exact le_rfl

theorem dyadic_range {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ dyadic x ∧ dyadic x ≤ 2*x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  have hl : 0 < ⌊1/x⌋₊ := Nat.floor_pos.mpr ((one_le_div hp).mpr hu)
  have ha : (2:ℝ)^exponent x ≤ 1/x := by
    apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ 1/x))
    exact_mod_cast Nat.pow_log_le_self 2 hl.ne'
  have hb : 1/x < (2:ℝ)^(exponent x+1) := by
    have he := (Nat.floor_lt (by positivity : 0 ≤ 1/x)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊1/x⌋₊)
    exact_mod_cast he
  rw [dyadic,ite_eq_left hp,discount]
  rw [le_div_iff₀ hp] at ha
  rw [div_lt_iff₀ hp,pow_succ] at hb
  constructor
  · rw [le_div_iff₀ (by positivity),mul_comm]; exact ha
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hb]

namespace Allocation

variable {V : Type} [Fintype V] {G : Net V} {j : ℕ} {a : Allocation V}

def inflate (a : Allocation V) (j : ℕ) : Allocation V :=
  { a with cap := fun w => if w.length < j then dyadic (a.cap w) else a.cap w }

theorem Rules.at_most (h : a.Rules G j) {w : List V} (hw : w.length ≤ j) : a.cap w ≤ 1 := by
  induction w with
  | nil => exact h.top.le
  | cons v w ih => exact (h.child w hw v).trans (ih (by simp at hw; omega))

theorem Rules.inflate_range (h : a.Rules G j) {w : List V} (hw : w.length ≤ j) :
    a.cap w ≤ (a.inflate j).cap w ∧ (a.inflate j).cap w ≤ 2*a.cap w := by
  simp only [inflate]
  split
  · exact dyadic_range (h.bounds w hw).1 (h.at_most hw)
  · exact ⟨le_rfl,by linarith only [(h.bounds w hw).1]⟩

theorem Rules.inflated (h : a.Rules G j) : (a.inflate j).Rules G j := by
  refine ⟨by simp [inflate,h.top],h.unit,?_,?_,h.add,?_,h.labels⟩
  · intro p hp
    obtain ⟨hc,hm⟩ := h.bounds p hp
    have ht := (h.inflate_range hp).1
    exact ⟨hc.trans ht,fun t => ⟨(hm t).1,(hm t).2.trans ht⟩⟩
  · intro p hp v
    simp only [inflate,ite_eq_left hp]
    split
    · exact dyadic_mono (h.child p hp v)
    · exact (h.child p hp v).trans (dyadic_range (h.bounds p hp.le).1 (h.at_most hp.le)).1
  · intro p hp t
    simp only [inflate,ite_eq_right (not_lt.mpr hp.ge)]
    exact h.leaf p hp t

theorem Rules.inflated_live (h : a.Rules G j) (hl : a.Live G j) :
    (a.inflate j).Live G j := by
  intro i hi w hw hp
  apply hl i hi w hw
  have he := (h.inflate_range (w:=w) ((in_words.mp hw).trans_le hi)).2
  linarith only [he,hp]

theorem Rules.inflated_value (h : a.Rules G j) (c : Cost V) {q : ℝ} (hq : 0 ≤ q) :
    (a.inflate j).phi G c j q ≤ 2*a.phi G c j q := by
  rw [phi,phi,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  have hn : 0 ≤ price j q i := by unfold price; split <;> first | exact hq | exact zero_le_one
  apply mul_le_mul_of_nonneg_left _ hn
  rw [layer,layer,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.inflate_range ((in_words.mp hp).trans_le
    (mem_range.mp hi))).2 (G.distance_pos ..)

end Allocation
end DirectedSteiner.Rounding
