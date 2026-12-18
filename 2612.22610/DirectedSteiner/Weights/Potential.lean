import DirectedSteiner.Powers

/-! Multiplicative weights for one label. The progress inequality holds for the current loss vector with no independence assumption. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace MW
variable {I : Type}

theorem logarithm {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    -Real.log (1-x) ≤ x + x^2 := by
  have hp : 0 < 1-x := by linarith
  have he : 1 ≤ (1-x)*Real.exp (x+x^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.quadratic_le_exp_of_nonneg (show 0 ≤ x+x^2 by positivity)) hp.le)
    have h : 0 ≤ 1-x-x^2-x^3 := by
      linarith only [hu,pow_le_pow_left₀ hx hu 2,pow_le_pow_left₀ hx hu 3]
    linarith only [mul_nonneg (sq_nonneg x) h]
  have h := Real.log_le_log one_pos he
  rw [Real.log_one,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  linarith

def weight (S : Finset I) (w : I → ℝ) := ∑ a ∈ S, w a
def prob (S : Finset I) (w : I → ℝ) (a : I) := w a / weight S w
def average (S : Finset I) (w L : I → ℝ) := ∑ a ∈ S, prob S w a * L a
def update (η : ℝ) (w L : I → ℝ) (a : I) := w a * (1-η*L a)
def debt (S : Finset I) (w : I → ℝ) (a : I) := Real.log (weight S w) - Real.log (w a)

variable {S : Finset I} {w L : I → ℝ} {η : ℝ} {a : I}

def Positive (S : Finset I) (w : I → ℝ) := ∀ a ∈ S, 0 < w a
def Bounded (S : Finset I) (L : I → ℝ) := ∀ a ∈ S, 0 ≤ L a ∧ L a ≤ 1

theorem Positive.total (hw : Positive S w) (hs : S.Nonempty) : 0 < weight S w :=
  sum_pos hw hs

theorem Positive.mass (hw : Positive S w) (hs : S.Nonempty) :
    ∑ a ∈ S, prob S w a = 1 := by
  rw [show (∑ a ∈ S, prob S w a) = weight S w / weight S w from
    (sum_div S w (weight S w)).symm,div_self (hw.total hs).ne']

theorem Positive.debt_nn (hw : Positive S w) (ha : a ∈ S) : 0 ≤ debt S w a := by
  apply sub_nonneg.mpr
  exact Real.log_le_log (hw a ha) (single_le_sum (fun i hi => (hw i hi).le) ha)

theorem Positive.next (hw : Positive S w) (hl : Bounded S L)
    (hη : 0 ≤ η) (hu : η ≤ 1/2) : Positive S (update η w L) := by
  intro i hi
  exact mul_pos (hw i hi) (sub_pos.mpr
    ((mul_le_of_le_one_right hη (hl i hi).2).trans_lt (by linarith)))

theorem identity (hw : Positive S w) (hs : S.Nonempty) (L : I → ℝ) (η : ℝ) :
    weight S (update η w L) / weight S w = 1 - η*average S w L := by
  conv_rhs => lhs; rw [← hw.mass hs]
  rw [average,mul_sum,← sum_sub_distrib,weight,sum_div]
  refine sum_congr rfl ?_
  intro i _
  simp only [update,prob,weight]
  ring

theorem progress (hw : Positive S w) (hl : Bounded S L) (hη : 0 ≤ η)
    (hu : η ≤ 1/2) (ha : a ∈ S) :
    η * (average S w L - L a - η) ≤ debt S w a - debt S (update η w L) a := by
  have hs : S.Nonempty := ⟨a,ha⟩
  have ht := hw.total hs
  have hn := (hw.next hl hη hu).total hs
  have hh := Real.log_le_sub_one_of_pos (div_pos hn ht)
  rw [Real.log_div hn.ne' ht.ne',identity hw hs] at hh
  have hb := mul_le_of_le_one_right hη (hl a ha).2
  have hp : 0 < 1 - η*L a := by linarith
  have he := mul_nonneg hη (hl a ha).1
  rw [debt,debt,show update η w L a = w a * (1-η*L a) from rfl,Real.log_mul (hw a ha).ne' hp.ne']
  linarith only [hh,logarithm he (hb.trans hu),pow_le_pow_left₀ he hb 2]

end MW
end DirectedSteiner.Rounding
