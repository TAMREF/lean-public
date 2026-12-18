import DirectedSteiner.Weights.Experts
import Mathlib.Data.Nat.Log

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize
open MW
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def rate (j J : ℕ) := 1 / (4*(j:ℝ)*J)
def iterations (j J m : ℕ) := 4*j*J*Nat.clog 2 (2*m)*(4*j*J)

def trained {I : Type} (E : Experts Unit I) (j J : ℕ) :=
  E.best (rate j J) (iterations j J (E.arms ()).card) (Experts.initial Unit I)

private theorem mixture_drop {I : Type} {S : Finset I} {w L y : I → ℝ} {η b : ℝ}
    (hw : Positive S w) (hl : Bounded S L) (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (hy : ∀ i ∈ S, 0 ≤ y i) (hs : ∑ i ∈ S, y i = 1)
    (hb : ∑ i ∈ S, y i * L i ≤ b) :
    η * (average S w L - b - η) ≤ (∑ i ∈ S, y i * debt S w i) -
      ∑ i ∈ S, y i * debt S (update η w L) i := by
  calc
    _ ≤ η * (average S w L - (∑ i ∈ S, y i * L i) - η) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub le_rfl hb) le_rfl) hη
    _ = ∑ i ∈ S, y i * (η * (average S w L - L i - η)) := by
      conv_rhs => enter [2,i]; rw [mul_left_comm]
      rw [← mul_sum]
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
    _ ≤ ∑ i ∈ S, y i * (debt S w i - debt S (update η w L) i) :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (MW.progress hw hl hη hu hi) (hy i hi)
    _ = _ := by simp only [mul_sub,sum_sub_distrib]

private theorem mixture_cumulative {I : Type} {E : Experts Unit I} {y : I → ℝ}
    {w : Weights Unit I} {η b : ℝ} (hu : E.labels = {()}) (he : E.Stable)
    (hy : ∀ i ∈ E.arms (), 0 ≤ y i) (hs : ∑ i ∈ E.arms (), y i = 1)
    (hb : ∀ u, E.Good u → ∑ i ∈ E.arms (), y i * E.loss u () i ≤ b)
    (hη : 0 ≤ η) (hr : η ≤ 1/2) (hw : E.Good w) (n : ℕ) :
    (n:ℝ) * (η * (E.played (E.best η n w) - b - η)) ≤
      ∑ i ∈ E.arms (), y i * debt (E.arms ()) (w ()) i := by
  have ht : () ∈ E.labels := by simp [hu]
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun i hi => mul_nonneg (hy i hi) ((hw () ht).debt_nn hi)
  | succ n ih =>
    have hd : η * (E.played w - b - η) ≤
        (∑ i ∈ E.arms (), y i * debt (E.arms ()) (w ()) i) -
        ∑ i ∈ E.arms (), y i * debt (E.arms ()) (E.advance η w ()) i := by
      rw [Experts.played,hu,sum_singleton]
      exact mixture_drop (hw () ht) (he w hw () ht) hη hr hy hs (hb w hw)
    have hnext := ih (hw.advance he hη hr)
    have hm : E.played (E.best η (n+1) w) ≤ E.played w ∧
        E.played (E.best η (n+1) w) ≤ E.played (E.best η n (E.advance η w)) := by
      simp only [Experts.best]
      split
      · exact ⟨le_rfl,by assumption⟩
      · rename_i h
        exact ⟨le_of_not_ge h,le_rfl⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans (add_le_add
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub hm.2 le_rfl) le_rfl) hη)
        (Nat.cast_nonneg n)).trans hnext)
      ((mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub hm.1 le_rfl) le_rfl) hη).trans hd))
    exact le_of_eq (by ring)

private theorem initial_debt {I : Type} {S : Finset I} {y : I → ℝ}
    (hm : 0 < S.card) (hs : ∑ i ∈ S, y i = 1) :
    (∑ i ∈ S, y i * debt S (Experts.initial Unit I ()) i) ≤
      (Nat.clog 2 (2*S.card) : ℝ) := by
  simp only [debt,weight,Experts.initial,sum_const,nsmul_eq_mul,mul_one,Real.log_one,
    sub_zero,← sum_mul,hs,one_mul]
  have hm' : (S.card:ℝ) ≤ 2^Nat.clog 2 (2*S.card) := by
    exact_mod_cast (show S.card ≤ 2*S.card by omega).trans (Nat.le_pow_clog (by decide) _)
  apply (Real.log_le_log (Nat.cast_pos.mpr hm) hm').trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

theorem mixture_bound {I : Type} {j J : ℕ} (hj : 0 < j) (hJ : 0 < J)
    (E : Experts Unit I) (hu : E.labels = {()}) (he : E.Stable)
    (y : I → ℝ) (hy : ∀ i ∈ E.arms (), 0 ≤ y i) (hs : ∑ i ∈ E.arms (), y i = 1)
    {b : ℝ} (hb : ∀ w, E.Good w → ∑ i ∈ E.arms (), y i * E.loss w () i ≤ b) :
    E.Good (trained E j J) ∧ E.played (trained E j J) ≤ b + 1/((j:ℝ)*J) := by
  have hm : 0 < (E.arms ()).card := by
    by_contra! hm
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hm),sum_empty] at hs
    exact zero_ne_one hs
  have ha : (2:ℝ) ≤ 4*j*J := by
    exact_mod_cast (show 2 ≤ 4*j by omega).trans (Nat.le_mul_of_pos_right _ hJ)
  have hη : 0 < rate j J := by unfold rate; positivity
  have hr : rate j J ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ha
  refine ⟨E.start.best he hη.le hr _,?_⟩
  let m := (E.arms ()).card
  have hc : 0 < Nat.clog 2 (2*m) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by change 0 < m at hm; simp; omega)
  have hn : (0:ℝ) < iterations j J m := by unfold iterations; positivity
  have hx : (iterations j J m:ℝ) * (rate j J * rate j J) = Nat.clog 2 (2*m) := by
    unfold iterations rate
    push_cast
    field_simp
  have bound : E.played (trained E j J) - b - rate j J ≤ rate j J := by
    apply le_of_mul_le_mul_left _ hη
    apply le_of_mul_le_mul_left _ hn
    rw [hx]
    exact (mixture_cumulative hu he hy hs hb hη.le hr E.start _).trans (initial_debt hm hs)
  have eq : 1/((j:ℝ)*J) = 4*rate j J := by unfold rate; field_simp
  linarith only [bound,hη,eq]

end DirectedSteiner.Rounding.Prize
