import DirectedSteiner.Rounding.Schedule
import Mathlib.Algebra.Order.Ring.Pow

/-! A batch of r repetitions halves every remaining continuation price.
No independence across labels within a trial is required. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


theorem half_miss {r : ℕ} (hr : 0 < r) : missRate r ^ r ≤ 1/2 := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have ha := (rate_range (show (1:ℝ) ≤ r by exact_mod_cast hr)).1
  have hx : (2:ℝ) ≤ (1+1/(r:ℝ))^r := by
    have h := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/(r:ℝ) by
      have : (0:ℝ) ≤ 1/r := by positivity
      linarith) r
    rw [mul_one_div,div_self hp.ne'] at h
    linarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left hx (pow_nonneg ha r)).trans
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg ha (by positivity))
  unfold missRate
  nlinarith [sq_nonneg (1/(r:ℝ))]

variable {V : Type} {G : Net V} {c : Cost V} {r q : ℝ} {g : Gamble V}
    {gs : List (Gamble V)}

def expected (T : Finset V) (q : ℝ) (g : Gamble V) :=
  g.mean.price none + q * ∑ t ∈ T, g.mean.price (some t)

theorem expected_mono (h : Regular G c r g) {u : ℝ} (hu : q ≤ u) :
    expected G.terminals q g ≤ expected G.terminals u g :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sum_nonneg (fun t _ => h.pos (some t))))

theorem estimate_mono (hr : 1 ≤ r) (h : Safe G c r gs) {u : ℝ} (hu : q ≤ u) :
    estimate G c r q gs ≤ estimate G c r u gs :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sum_nonneg (fun t _ => h.positive hr t)))

theorem cons_estimate (G : Net V) (c : Cost V) (r q : ℝ) (g : Gamble V)
    (gs : List (Gamble V)) :
    estimate G c r q (g::gs) =
      expected G.terminals q g + estimate G c r (q*missRate r) gs := by
  simp only [estimate,credit,initial,expected,sum_add_distrib,← mul_sum]
  ring

theorem repeat_estimate (h : Regular G c r g) (hr : 1 ≤ r) (hq : 0 ≤ q)
    (gs : List (Gamble V)) (n : ℕ) :
    estimate G c r q (List.replicate n g ++ gs) ≤
      n * expected G.terminals q g + estimate G c r (q*missRate r^n) gs := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,cons_estimate]
    have hu := mul_le_of_le_one_right hq (rate_range hr).2
    have hx := ih (mul_nonneg hq (rate_range hr).1)
    have hh := mul_le_mul_of_nonneg_left (expected_mono h hu) (Nat.cast_nonneg (α:=ℝ) n)
    rw [pow_succ',← mul_assoc q (missRate r),Nat.cast_succ]
    linarith only [hx,hh]

theorem batch {n : ℕ} (hn : 0 < n) (h : Regular G c n g) (hq : 0 ≤ q)
    (hs : Safe G c n gs) :
    estimate G c n q (List.replicate n g ++ gs) ≤
      n * expected G.terminals q g + estimate G c n (q/2) gs := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (repeat_estimate h hr hq gs n).trans
  apply add_le_add le_rfl
  apply estimate_mono hr hs
  exact (mul_le_mul_of_nonneg_left (half_miss hn) hq).trans_eq (by ring)

end DirectedSteiner.Rounding
