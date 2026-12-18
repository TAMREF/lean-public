import DirectedSteiner.Lower.Frontier

/-! A single loss envelope for all symbol lengths at one vertex limit. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open SAT Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

def envelopeLoss (x : ℝ) := two (10000000 * shape (lg (4*x)))

private theorem shape_bound {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : b ≤ 64*a) :
    shape b ≤ 112 * shape a := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hpow : b^((2:ℝ)/3) ≤ 16*a^((2:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,shape_cube hq.le,shape_cube hp.le]
    exact (pow_le_pow_left₀ hq.le h 2).trans_eq (by ring)
  have hlog : lg b ≤ 7*lg a := by
    apply (log_mono hq h).trans
    have h64 : two 6 = 64 := by
      rw [show (6:ℝ) = ↑(6:ℕ) by norm_num,two_nat]
      norm_num
    have he : lg (two 6*a) = 6 + lg a :=
      (Real.logb_mul (two_pos _).ne' hp.ne').trans (congrArg (· + lg a) (log_two _))
    rw [← h64,he]
    linarith [Encoding.log_one ha]
  unfold shape
  exact (mul_le_mul hpow hlog (by linarith [Encoding.log_one hb]) (by positivity)).trans_eq
    (by ring)

private theorem overhead_bound {x : ℝ} (hx : 2 ≤ x) {s : ℕ} (hs : 0 < s)
    (hu : s ≤ ⌈x⌉₊^3) : (overhead s:ℝ) ≤ envelopeLoss x := by
  have hc : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
  have ht : 2 ≤ ⌈x⌉₊^3 := hc.trans (Nat.le_self_pow (by decide) _)
  have ha : 2 ≤ lg (4*x) := by
    apply (two_le (show 0 < 4*x by linarith)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith
  have hl : lg (↑(⌈x⌉₊^3:ℕ)) ≤ 3 * lg (4*x) := by
    rw [Nat.cast_pow]
    have hcx : (⌈x⌉₊:ℝ) ≤ 4*x := (Tradeoff.round_up (by linarith : 1 ≤ x)).trans (by linarith)
    apply (log_mono (by positivity) (pow_le_pow_left₀ (by positivity) hcx 3)).trans_eq
    unfold lg
    rw [Real.logb_pow]
    norm_num
  have hb : (bits s:ℝ) ≤ 64 * lg (4*x) := by
    have hm : bits s ≤ bits (⌈x⌉₊^3) := Nat.clog_mono_right _ (Nat.mul_le_mul_left _ hu)
    apply (Nat.cast_le.mpr hm).trans
    linarith only [bits_log ht,hl,ha]
  have hv : 2 ≤ (bits s:ℝ) := by exact_mod_cast bits_lower hs
  have hp : 1 ≤ shape (lg (4*x)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
      (Encoding.log_one ha)
  apply (sharp_overhead hs).trans
  apply two_mono.monotone
  linarith only [hp,shape_bound ha hv hb]

theorem loss_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ envelopeLoss x ∧ (bits ⌈x⌉₊:ℝ) ≤ envelopeLoss x ∧
    ∀ s : ℕ, 0 < s → s ≤ ⌈x⌉₊^3 → (overhead s:ℝ) ≤ envelopeLoss x := by
  have hp : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hb : (bits ⌈x⌉₊:ℝ) ≤ envelopeLoss x :=
    (Nat.cast_le.mpr (Tradeoff.bits_le _)).trans
      (overhead_bound hx hp (Nat.le_self_pow (by decide) _))
  have hl : 2 ≤ (bits ⌈x⌉₊:ℝ) := by exact_mod_cast bits_lower hp
  exact ⟨by linarith,hb,fun _ hs hu => overhead_bound hx hs hu⟩

theorem loss_top : Tendsto envelopeLoss atTop atTop := by
  apply tendsto_atTop_mono' _ _ (bits_top.comp (tendsto_nat_ceil_atTop (α:=ℝ)))
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  exact (loss_bounds hx).2.1

end DirectedSteiner.Lower
