import DirectedSteiner.Tradeoff.Dominance
import DirectedSteiner.Lower.CertifiedVolume

noncomputable section
open Finset Filter
open scoped Classical
namespace DirectedSteiner.Tradeoff.Target
open SAT

def powerPrice (γ : ℝ) (n : ℕ) : ℕ := 2^⌈(Nat.clog 2 n : ℝ)^γ⌉₊
def fourthPrice (n : ℕ) := (Nat.clog 2 n)^4

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem double_log {x : ℝ} (hx : 0 < x) : lg (2*x) = 1 + lg x := by
  have htwo : lg 2 = 1 := by simpa only [two_one] using log_two 1
  exact (Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne').trans (congrArg (· + lg x) htwo)

private theorem height_check {s h u : ℕ} (hs : 0 < s) (hh : h ≤ s)
    (hx : 4 + lg s ≤ ((u/2 : ℕ) : ℝ)) :
    6*h * 2^(u/2) ≤ 2^u := by
  have hbound : 6*h ≤ 2^(u/2) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,← two_nat]
    calc
      _ ≤ 2 * (3 * ((h:ℝ) + 1)) := by linarith
      _ ≤ _ := by
        apply (le_two (by positivity)).mpr
        rw [double_log (by positivity)]
        linarith only [hx,log_height hs hh]
  apply (Nat.mul_le_mul_right _ hbound).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem threshold_window (P : Target) :
    ∀ᶠ s : ℕ in atTop, ∀ v : P.Valid s,
      let t := v.pair
      let M := 2^(t.u/2)
      2 ≤ M ∧ 6*t.h*M ≤ 2^t.u ∧
      ∀ n : ℕ, 4*s ≤ n → lg n ≤ t.timeExponent →
        2 ≤ powerPrice P.γ n ∧ powerPrice P.γ n ≤ M ∧
        2 ≤ fourthPrice n ∧ fourthPrice n ≤ M := by
  filter_upwards [P.small_power 8,small_log 8 (by norm_num)] with s hx he v
  let t := v.pair
  have hs := v.positive
  have hu : P.gain s ≤ (t.u:ℝ) := Nat.le_ceil _
  have hslack := (P.gain_ge hs).trans hu
  have hbase : (256:ℝ) ≤ t.u := by
    exact (show (256:ℝ) ≤ slack s by exact_mod_cast (base_large hs).trans (margin s)).trans hslack
  have hhalf : (t.u:ℝ) ≤ 2 * ((t.u/2 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show t.u ≤ 2 * (t.u/2) + 1 by omega)
  have hpos : 0 < t.u/2 := by
    have : 256 ≤ t.u := by exact_mod_cast hbase
    omega
  refine ⟨Nat.le_self_pow hpos.ne' 2,
    height_check hs t.size (by linarith only [he,hslack,hbase,hhalf]),?_⟩
  intro n hn hl
  have hlow := v.low hn
  have hp : 0 < lg n := zero_lt_one.trans_le hlow
  have hcl : 2 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2^1 < n)
  have hcl' : 0 < (Nat.clog 2 n : ℝ) := by exact_mod_cast (show 0 < Nat.clog 2 n by omega)
  have hupper : (Nat.clog 2 n : ℝ) ≤ 2 * lg n :=
    (clog_real (by omega : 1 < n)).trans (by linarith only [hlow])
  refine ⟨Nat.le_self_pow (Nat.ceil_pos.mpr (by positivity : 0 < (Nat.clog 2 n : ℝ)^P.γ)).ne' 2,
    Nat.pow_le_pow_right (by decide) (Nat.ceil_le.mpr ?_),
    hcl.trans (Nat.le_self_pow (by decide) _),?_⟩
  · have hpow := (ratio_bound v (by norm_num : (0:ℝ) < 8) hx hn hl).trans hu
    calc
      _ ≤ (2 * lg n)^P.γ := Real.rpow_le_rpow hcl'.le hupper P.ratio
      _ = (2:ℝ)^P.γ * (lg n)^P.γ := Real.mul_rpow (by norm_num) hp.le
      _ ≤ 2 * (lg n)^P.γ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) P.gamma_lt.le).trans_eq
          (Real.rpow_one _)) (by positivity)
      _ ≤ ((t.u/2 : ℕ):ℝ) := by linarith only [hpow,hbase,hhalf]
  · unfold fourthPrice
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← two_nat]
    apply (le_two (by positivity)).mpr
    have hlg := (log_mono hcl' hupper).trans_eq (double_log hp)
    change Real.logb 2 _ ≤ _
    rw [Real.logb_pow]
    change (↑(4:ℕ):ℝ) * lg (Nat.clog 2 n) ≤ ((t.u/2 : ℕ):ℝ)
    push_cast
    linarith only [v.log_size hn hl,hlg,he,hslack,hbase,hhalf]

end DirectedSteiner.Tradeoff.Target
