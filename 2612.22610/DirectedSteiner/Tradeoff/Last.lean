import DirectedSteiner.Tradeoff.First
import DirectedSteiner.Tradeoff.Domain

/-! At the next scale the time envelope is above the cutoff, even if
that scale was never tried. Its product bound controls the current ratio. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT
namespace Saving

variable {P : Saving} {s l : ℕ}

theorem next_power (w : Window P s l) :
    (index (2*l):ℝ)^(P.beta-P.ε) ≤ (2414:ℝ)^(P.beta-P.ε) *
      ((s:ℝ)^P.power*(2*(P.count s l:ℝ)*slack s)) := by
  have hu : (1:ℝ) ≤ P.count s l := by exact_mod_cast w.count_pos
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos w.positive
  have hx : (1:ℝ) ≤ 2*(P.count s l:ℝ)*slack s :=
    one_le_mul_of_one_le_of_one_le (by linarith) ha
  have he : (l:ℝ)^P.beta ≤ (s:ℝ)*(2*(P.count s l:ℝ)*slack s) :=
    w.below.trans_eq (by ring)
  have hi : (index (2*l):ℝ) = 2414*l := by rw [index_val]; push_cast; ring
  rw [hi,Real.mul_rpow (by norm_num) (by positivity),P.saved_power (x:=(l:ℝ)) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.rpow_le_rpow (by positivity) he P.power_pos.le).trans
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hx P.power_lt.le).trans_eq (Real.rpow_one _)) (by positivity)

variable {C : ℝ} {B : Bounds}

theorem affordable (r : Ready P B s C) (w : Window P s l) (ht : ¬ P.Fast B s (2*l)) :
    B.quality P.θ (index l) ≤ (P.count s l:ℝ)/2 := by
  let x := index (2*l)
  let z := (s:ℝ)^P.power*(slack s:ℝ)^4
  have hs := w.positive
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hs
  have hz : 0 < z := by unfold z; positivity
  have hx : P.low s ≤ x := w.low.trans (Nat.cast_le.mpr
    (show l ≤ index (2*l) by unfold index; omega))
  have hxt : z ≤ B.time P.θ x := (P.cut_lower s).trans (le_of_not_ge ht)
  have hq : 0 ≤ B.quality P.θ x := zero_le_one.trans (B.one ..)
  have hc : 4*(C*(2414:ℝ)^(P.beta-P.ε)) ≤ (slack s:ℝ)^3 := by
    have := r.margin
    have hb := (le_self_pow₀ ha (show 3 ≠ 0 by decide))
    linarith
  apply (B.monotone P.theta_pos.le
    (show index l ≤ x by unfold x index; omega)).trans
  apply le_of_mul_le_mul_left _ hz
  calc
    z*B.quality P.θ x ≤ B.time P.θ x*B.quality P.θ x := mul_le_mul_of_nonneg_right hxt hq
    _ ≤ _ := r.bound x hx
    _ ≤ C*((2414:ℝ)^(P.beta-P.ε)*((s:ℝ)^P.power*(2*(P.count s l:ℝ)*slack s))) :=
      mul_le_mul_of_nonneg_left (next_power w) r.constant.le
    _ = 4*(C*(2414:ℝ)^(P.beta-P.ε))*((s:ℝ)^P.power * slack s * (P.count s l:ℝ)/2) := by ring
    _ ≤ (slack s:ℝ)^3 * ((s:ℝ)^P.power * slack s * (P.count s l:ℝ)/2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = z*((P.count s l:ℝ)/2) := by unfold z; ring

def Covers (P : Saving) (t : Pair s) (B : Bounds) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → lg n ≤ t.timeExponent → lg k ≤ t.termExponent →
    B.tau n k ≤ P.cut s ∧ lg (3*((t.h:ℝ)+1)) + B.lam n k < t.u

theorem successful (r : Ready P B s C) :
    ∃ l ∈ P.levels s, ∃ w : Window P s l, P.Covers w.trial B := by
  obtain ⟨l,hl,ht,hn⟩ := last_fast r.first_fast
  obtain ⟨_,ha,hb⟩ := member.mp hl
  let w : Window P s l := ⟨r.positive,ha,hb,r.short⟩
  refine ⟨l,hl,w,?_⟩
  intro n k hp hq hs hk
  obtain ⟨hx,hy⟩ := B.transfer hp hq (hs.trans w.sizes.1) (hk.trans w.sizes.2)
  refine ⟨hx.trans ht,?_⟩
  have hm := hy.trans (affordable r w hn)
  have hg := height_small w.positive w.group_small
  have hu : (slack s:ℝ) ≤ P.count s l := Nat.cast_le.mpr w.samples
  change lg (3*((groups s l:ℝ)+1)) + B.lam n k < P.count s l
  linarith

end Saving
end DirectedSteiner.Tradeoff
