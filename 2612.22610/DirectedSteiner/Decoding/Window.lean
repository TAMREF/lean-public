import DirectedSteiner.Tradeoff.Last

/-! Last fast scale for the sharper syndrome-decoding product.
The integer cutoff and the finite search domain use only the input size. -/

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Decoding
open Tradeoff SAT

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def cutoff (s : ℕ) := s / slack s

def fits {s : ℕ} (t : Pair s) :=
  s ≤ t.h * cutoff s ∧ t.h * t.u * overhead s ≤ cutoff s ∧
    t.h * bits s ≤ cutoff s

def covers {s : ℕ} (B : Bounds) (t : Pair s) :=
  ∀ n k : ℕ, 0 < n → 0 < k → lg n ≤ t.timeExponent → lg k ≤ t.termExponent →
    B.tau n k ≤ cutoff s ∧ lg (3*((t.h:ℝ)+1)) + B.lam n k < t.u

-- The window lemmas depend on ε through the integer upper endpoint only.
-- Vary ε at a single size to realize the required endpoint exactly.
private theorem matching_cut (P : Saving) :
    ∀ᶠ s : ℕ in atTop, ∃ Q : Saving, Q.θ = P.θ ∧ Q.cut s = cutoff s := by
  filter_upwards [absorbed (C:=2) (r:=(5:ℕ)) (by positivity) P.power_lt,
    eventually_gt_atTop (0:ℕ)] with s he hs
  rw [Real.rpow_one,Real.rpow_natCast] at he
  have ha : (1:ℝ) < slack s := by
    exact_mod_cast (show 1 < 256 by decide).trans_le ((base_large hs).trans (margin _))
  have hcut : P.cut s ≤ cutoff s := by
    apply (Nat.le_div_iff_mul_le (slack_pos hs)).mpr
    have h : (P.cut s:ℝ)*slack s ≤ s := calc
      _ ≤ 2*(s:ℝ)^P.power*(slack s:ℝ)^4*slack s :=
        mul_le_mul_of_nonneg_right (P.cut_upper hs) (by positivity)
      _ = 2*(s:ℝ)^P.power*(slack s:ℝ)^5 := by ring
      _ ≤ _ := he
    exact_mod_cast h
  let f := fun e : ℝ => (s:ℝ)^((P.beta-e)/P.beta)*(slack s:ℝ)^4
  have hf : ContinuousOn f (Set.Icc 0 P.ε) := by
    simp only [f,Real.rpow_def_of_pos (Nat.cast_pos.mpr hs : (0:ℝ) < s)]
    fun_prop
  have hl : f P.ε ≤ (cutoff s:ℝ) := (P.cut_lower s).trans (Nat.cast_le.mpr hcut)
  have hu : (cutoff s:ℝ) < f 0 := by
    apply lt_of_le_of_lt (Nat.cast_le.mpr (show cutoff s ≤ s from Nat.div_le_self _ _))
    unfold f
    rw [sub_zero,div_self P.beta_pos.ne',Real.rpow_one]
    exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ ha (by decide))
  obtain ⟨e,he,hev⟩ := intermediate_value_Icc' P.positive.le hf
    (show (cutoff s:ℝ) ∈ Set.Icc (f P.ε) (f 0) from ⟨hl,hu.le⟩)
  have hepos : 0 < e := lt_of_le_of_ne he.1 (by
    intro h
    rw [h,hev] at hu
    exact hu.false)
  let Q : Saving := ⟨P.θ,e,hepos,he.2.trans P.le,P.one⟩
  refine ⟨Q,rfl,?_⟩
  change ⌈f e⌉₊ = _
  rw [hev,Nat.ceil_natCast]

private theorem square_bound {P : Saving} {s x : ℕ} (hs : 0 < s) (hx : P.low s ≤ x) :
    s ≤ x^2 := by
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hs
  have h : (s:ℝ) ≤ (x:ℝ)^2 := calc
    _ ≤ (s:ℝ)*(slack s:ℝ)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
    _ = (P.low s)^P.beta := (P.low_power s).symm
    _ ≤ (x:ℝ)^P.beta := Real.rpow_le_rpow (zero_le_one.trans (P.low_pos hs)) hx P.beta_pos.le
    _ ≤ (x:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le ((P.low_pos hs).trans hx) P.beta_upper
    _ = _ := Real.rpow_two _
  exact_mod_cast h

private theorem size_bound {P : Saving} {s : ℕ} (hs : 0 < s) (hc : P.cut s = cutoff s) :
    (s:ℝ) ≤ 2*(P.cut s:ℝ)*slack s := by
  have ha : 0 < slack s := slack_pos hs
  have hp : 0 < P.cut s := Nat.ceil_pos.mpr (by positivity)
  have hu := Nat.le_mul_of_pos_left (slack s) hp
  have hv := Nat.lt_div_mul_add (a:=s) ha
  change s < cutoff s * slack s + slack s at hv
  rw [← hc] at hv
  exact_mod_cast (show s ≤ 2*P.cut s*slack s by rw [mul_assoc]; omega)

private theorem first_fast {P : Saving} {s : ℕ} {B : Bounds} (hs : 0 < s)
    (hc : P.cut s = cutoff s) (hm : 8*(2414:ℝ)^P.beta ≤ slack s)
    (bound : ∀ x : ℕ, s ≤ x^2 →
      B.time P.θ x * B.quality P.θ x * (slack s:ℝ)^6 ≤ (x:ℝ)^P.beta) :
    P.Fast B s (P.first s) := by
  let x := Saving.index (P.first s)
  have hx : P.low s ≤ x := (P.first_ge s).trans (Nat.cast_le.mpr (Saving.index_ge _))
  have hu : (x:ℝ) ≤ 2414*P.low s := by
    unfold x
    rw [Saving.index_val]
    linarith [P.first_le hs]
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast slack_pos hs
  have hv : 2*(2414:ℝ)^P.beta ≤ (slack s:ℝ)^3 := by
    linarith [le_self_pow₀ ha (show 3 ≠ 0 by decide)]
  have hh : 0 < slack s := slack_pos hs
  have ht : 0 ≤ B.time P.θ x := (Nat.cast_nonneg _).trans (B.time_lower ..)
  change B.time P.θ x ≤ (P.cut s:ℝ)
  have hq : 1 ≤ B.quality P.θ x := B.one ..
  apply (le_mul_of_one_le_right ht hq).trans
  apply le_of_mul_le_mul_right _ (show 0 < (slack s:ℝ)^6 by positivity)
  calc
    _ ≤ (x:ℝ)^P.beta := bound x (square_bound hs hx)
    _ ≤ (2414*P.low s)^P.beta := Real.rpow_le_rpow (by positivity) hu P.beta_pos.le
    _ = (2414:ℝ)^P.beta*((s:ℝ)*(slack s:ℝ)^2) := by
      rw [Real.mul_rpow (by norm_num) (zero_le_one.trans (P.low_pos hs)),P.low_power]
    _ ≤ (2414:ℝ)^P.beta*((2*(P.cut s:ℝ)*slack s)*(slack s:ℝ)^2) := by
      gcongr
      exact size_bound hs hc
    _ = (2*(2414:ℝ)^P.beta)*((P.cut s:ℝ)*(slack s:ℝ)^3) := by ring
    _ ≤ (slack s:ℝ)^3*((P.cut s:ℝ)*(slack s:ℝ)^3) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

private theorem affordable {P : Saving} {s l : ℕ} {B : Bounds} (w : Saving.Window P s l)
    (hc : P.cut s = cutoff s) (hm : 8*(2414:ℝ)^P.beta ≤ slack s)
    (bound : ∀ x : ℕ, s ≤ x^2 →
      B.time P.θ x * B.quality P.θ x * (slack s:ℝ)^6 ≤ (x:ℝ)^P.beta)
    (hn : ¬P.Fast B s (2*l)) :
    B.quality P.θ (Saving.index l) ≤ (P.count s l:ℝ)/2 := by
  let x := Saving.index (2*l)
  have hx : P.low s ≤ x := w.low.trans (Nat.cast_le.mpr
    (show l ≤ Saving.index (2*l) by unfold Saving.index; omega))
  have hi : (x:ℝ) = 2414*l := by
    unfold x
    rw [Saving.index_val]
    push_cast
    ring
  have hh : 0 < slack s := slack_pos w.positive
  have ha : (1:ℝ) ≤ slack s := by exact_mod_cast hh
  have hv : 8*(2414:ℝ)^P.beta ≤ (slack s:ℝ)^4 :=
    hm.trans (le_self_pow₀ ha (show 4 ≠ 0 by decide))
  have ht : (P.cut s:ℝ) ≤ B.time P.θ x := le_of_not_ge hn
  have hq : 0 ≤ B.quality P.θ x := zero_le_one.trans (B.one ..)
  have hp : 0 < P.cut s := w.pos.trans_le w.high
  apply (B.monotone P.theta_pos.le
    (show Saving.index l ≤ x by unfold x Saving.index; omega)).trans
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ) < P.cut s)
  apply le_of_mul_le_mul_right _ (show 0 < (slack s:ℝ)^6 by positivity)
  calc
    _ ≤ B.time P.θ x*B.quality P.θ x*(slack s:ℝ)^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hq) (by positivity)
    _ ≤ (x:ℝ)^P.beta := bound x (square_bound w.positive hx)
    _ = (2414:ℝ)^P.beta*(l:ℝ)^P.beta := by
      rw [hi,Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2414:ℝ)^P.beta*(2*(P.count s l:ℝ)*((s:ℝ)*slack s)) :=
      mul_le_mul_of_nonneg_left w.below (by positivity)
    _ ≤ (2414:ℝ)^P.beta*(2*(P.count s l:ℝ)*((2*(P.cut s:ℝ)*slack s)*slack s)) := by
      gcongr
      exact size_bound w.positive hc
    _ = (8*(2414:ℝ)^P.beta)*((P.cut s:ℝ)*(P.count s l/2)*(slack s:ℝ)^2) := by ring
    _ ≤ (slack s:ℝ)^4*((P.cut s:ℝ)*(P.count s l/2)*(slack s:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

private theorem fits_trial {P : Saving} {s l : ℕ} (w : Saving.Window P s l)
    (hc : P.cut s = cutoff s) : fits w.trial := by
  have hu : l ≤ cutoff s := w.high.trans_eq hc
  have hb : s ≤ l*w.trial.h := by
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr w.group_pos : (0:ℝ) < _)).mp w.block
  have hl : (1:ℝ) ≤ l := by exact_mod_cast w.pos
  have ht := w.terminals.trans (Real.rpow_le_rpow_of_exponent_le hl P.one)
  rw [Real.rpow_one,Pair.termExponent] at ht
  have hterm : w.trial.h*w.trial.u*overhead s ≤ cutoff s :=
    (show w.trial.h*w.trial.u*overhead s ≤ l by exact_mod_cast ht).trans hu
  refine ⟨hb.trans ?_,hterm,le_trans ?_ hterm⟩
  · rw [mul_comm l]
    exact Nat.mul_le_mul_left _ hu
  · exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ w.trial.samples) (bits_le _)

theorem successful (P : Saving) (B : Bounds) :
    ∀ᶠ s : ℕ in atTop,
      (∀ x : ℕ, s ≤ x^2 →
        B.time P.θ x * B.quality P.θ x * (slack s:ℝ)^6 ≤ (x:ℝ)^P.beta) →
      ∃ t : Pair s, fits t ∧ covers B t := by
  filter_upwards [matching_cut P,eventually_gt_atTop (0:ℕ),
    slack_top.eventually (eventually_ge_atTop (8*(2414:ℝ)^P.beta))]
    with s hq hs hm
  obtain ⟨Q,hθ,hc⟩ := hq
  have hβ : Q.beta = P.beta := by rw [Saving.beta,Saving.beta,hθ]
  rw [← hβ] at hm
  rw [← hβ,← hθ]
  intro bound
  obtain ⟨l,hl,ht,hn⟩ := Saving.last_fast (first_fast hs hc hm bound)
  obtain ⟨_,ha,hb⟩ := Saving.member.mp hl
  let w : Saving.Window Q s l := ⟨hs,ha,hb,hc.trans_le (Nat.div_le_self _ _)⟩
  refine ⟨w.trial,fits_trial w hc,?_⟩
  intro n k hp hk hs' hk'
  obtain ⟨hx,hy⟩ := B.transfer hp hk (hs'.trans w.sizes.1) (hk'.trans w.sizes.2)
  refine ⟨by rw [← hc]; exact hx.trans ht,?_⟩
  have hratio := hy.trans (affordable w hc hm bound hn)
  have hg := height_small hs w.group_small
  have hu : (slack s:ℝ) ≤ Q.count s l := Nat.cast_le.mpr w.samples
  change lg (3*((Saving.groups s l:ℝ)+1)) + B.lam n k < Q.count s l
  linarith

end DirectedSteiner.Decoding
