import DirectedSteiner.Weights.Potential

/-! Keep the best iterate. The comparison vector chooses a fixed leaf for each label while every loss can depend on the entire current state. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace MW
abbrev Weights (T I : Type) := T → I → ℝ

structure Experts (T I : Type) where
  labels : Finset T
  arms : T → Finset I
  loss : Weights T I → Weights T I

namespace Experts
variable {T I : Type} (E : Experts T I)

def Good (w : Weights T I) := ∀ t ∈ E.labels, Positive (E.arms t) (w t)
def Stable := ∀ w, E.Good w → ∀ t ∈ E.labels, Bounded (E.arms t) (E.loss w t)
def Fixed (f : T → I) := ∀ t ∈ E.labels, f t ∈ E.arms t

def played (w : Weights T I) :=
  ∑ t ∈ E.labels, average (E.arms t) (w t) (E.loss w t)
def benchmark (w : Weights T I) (f : T → I) :=
  ∑ t ∈ E.labels, E.loss w t (f t)
def potential (w : Weights T I) (f : T → I) :=
  ∑ t ∈ E.labels, debt (E.arms t) (w t) (f t)

def advance (η : ℝ) (w : Weights T I) : Weights T I :=
  fun t => update η (w t) (E.loss w t)

def best (η : ℝ) : ℕ → Weights T I → Weights T I
  | 0, w => w
  | n+1, w =>
    let u := best η n (E.advance η w)
    if E.played w ≤ E.played u then w else u

variable {E} {w : Weights T I} {η : ℝ} {f : T → I} {b : ℝ}

theorem Good.advance (hw : E.Good w) (hl : E.Stable) (hη : 0 ≤ η) (hu : η ≤ 1/2) :
    E.Good (E.advance η w) :=
  fun t ht => (hw _ ht).next (hl w hw t ht) hη hu

theorem Good.best (hw : E.Good w) (hl : E.Stable) (hη : 0 ≤ η) (hu : η ≤ 1/2) (n : ℕ) :
    E.Good (E.best η n w) := by
  induction n generalizing w with
  | zero => exact hw
  | succ n ih =>
    simp only [Experts.best]
    split
    · exact hw
    · exact ih (hw.advance hl hη hu)

theorem drop (hw : E.Good w) (hl : E.Stable) (hη : 0 ≤ η) (hu : η ≤ 1/2) (hf : E.Fixed f) :
    η*(E.played w - E.benchmark w f - E.labels.card * η) ≤
      E.potential w f - E.potential (E.advance η w) f := by
  have he := sum_le_sum (s:=E.labels) (fun t ht =>
    progress (hw t ht) (hl w hw t ht) hη hu (hf t ht))
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib] at he
  exact he

theorem cumulative (hw : E.Good w) (hl : E.Stable) (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (hf : E.Fixed f) (hb : ∀ w, E.Good w → E.benchmark w f ≤ b) (n : ℕ) :
    (n:ℝ) * (η * (E.played (E.best η n w) - b - E.labels.card * η)) ≤ E.potential w f := by
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg (fun t ht => (hw t ht).debt_nn (hf t ht))
  | succ n ih =>
    have hh := drop hw hl hη hu hf
    have hh' := ih (hw.advance hl hη hu)
    have he : E.played (E.best η (n+1) w) ≤ E.played w ∧
        E.played (E.best η (n+1) w) ≤ E.played (E.best η n (E.advance η w)) := by
      simp only [best]
      split
      · exact ⟨le_rfl,by assumption⟩
      · rename_i h; exact ⟨le_of_not_ge h,le_rfl⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans (add_le_add
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub he.2 le_rfl) le_rfl) hη)
        (Nat.cast_nonneg n)).trans hh')
      ((mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub he.1 (hb w hw)) le_rfl) hη).trans hh))
    exact le_of_eq (by ring)

def initial (T I : Type) : Weights T I := fun _ _ => 1

theorem start (E : Experts T I) : E.Good (initial T I) := fun _ _ _ _ => one_pos

theorem initial_bound (hf : E.Fixed f) {N j : ℕ} 
    (hs : ∀ t ∈ E.labels, (E.arms t).card ≤ N^j) :
    E.potential (initial T I) f ≤ (E.labels.card : ℝ) * (j*N) := by
  apply le_trans _ (show (∑ _t ∈ E.labels, (j:ℝ)*N) = _ from by
    rw [sum_const,nsmul_eq_mul]).le
  apply sum_le_sum
  intro t ht
  simp only [debt,weight,initial,sum_const,nsmul_eq_mul,mul_one,Real.log_one,sub_zero]
  have hp : 0 < (E.arms t).card := card_pos.mpr ⟨_,hf t ht⟩
  have he : ((E.arms t).card:ℝ) ≤ (N:ℝ)^j := by exact_mod_cast hs t ht
  apply (Real.log_le_log (Nat.cast_pos.mpr hp) he).trans
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Experts
end MW
end DirectedSteiner.Rounding
