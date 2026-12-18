import DirectedSteiner.Lower.TwoPrices

/-! Turning the power lower bound into the claimed size exclusion. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem log_order {η B : ℝ} (he : 0 ≤ η) (hb : 0 < B) {L C N p r : ℕ}
    (hl : 0 < L) (hc : 0 < C) (hn : 2^L ≤ N) (hu : N ≤ (2^L)^C)
    (ha : C * B * ((C:ℝ)*L)^η < p) (hr : N^p ≤ r^C) :
    two (B * (lg N)^(1+η)) < r := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hlg : (L:ℝ) ≤ lg N := by
    apply (two_le hN).mp
    rw [two_nat]
    exact_mod_cast hn
  have hpos : 0 < lg N := (Nat.cast_pos.mpr hl).trans_le hlg
  have hupper : lg N ≤ (C:ℝ)*L := by
    apply (le_two hN).mp
    rw [mul_comm,← two_pow,two_nat]
    exact_mod_cast hu
  have hsmall : (C:ℝ)*B*(lg N)^η < p := by
    apply lt_of_le_of_lt _ ha
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hupper he) (by positivity)
  have hexp : B*(lg N)^(1+η)*C < lg N*p := by
    rw [Real.rpow_add hpos,Real.rpow_one]
    exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left hsmall hpos)
  by_contra! h
  have hpow : (N:ℝ)^p ≤ two (B*(lg N)^(1+η))^C :=
    (show (N:ℝ)^p ≤ (r:ℝ)^C by exact_mod_cast hr).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg r) h C)
  have hlt := two_mono hexp
  rw [← two_pow,← two_pow,two_log hN] at hlt
  exact hlt.not_ge hpow

end DirectedSteiner.Lower
