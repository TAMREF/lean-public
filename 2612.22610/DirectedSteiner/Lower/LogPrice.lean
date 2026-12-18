import DirectedSteiner.Lower.TwoPrices

/-! Rounding the large arc price to a power of two while retaining the required gap. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem log_price {γ B : ℝ} (hg : 0 ≤ γ) (hb : 0 < B) {L C N k : ℕ}
    (hl : 0 < L) (hn : 2^L ≤ N) (hu : N ≤ (2^L)^C)
    (ha : (B * ((C:ℝ)*L)^γ + 2) * k ≤ (L:ℝ)) :
    ∃ t : ℕ, 2 ≤ 2^t ∧ (2^t)^k ≤ N ∧ two (B * (lg N)^γ) ≤ (1/2:ℝ)*2^t := by
  let a := B * ((C:ℝ)*L)^γ
  let t := ⌈a⌉₊ + 1
  have ht : (t:ℝ) ≤ a + 2 := by
    unfold t
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (by unfold a; positivity : 0 ≤ a)]
  have htk : t*k ≤ L := by
    have h : (t:ℝ)*k ≤ L :=
      (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg k)).trans ha
    exact_mod_cast h
  have hn' : (0:ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2^L) hn
  have hlower : (L:ℝ) ≤ lg N := by
    apply (two_le hn').mp
    rw [two_nat]
    exact_mod_cast hn
  have hupper : lg N ≤ (C:ℝ)*L := by
    apply (le_two hn').mp
    rw [mul_comm, ← two_pow, two_nat]
    exact_mod_cast hu
  have hlg : 0 ≤ lg N := (Nat.cast_pos.mpr hl).le.trans hlower
  have hprice : B*(lg N)^γ ≤ ↑⌈a⌉₊ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlg hupper hg) hb.le).trans (Nat.le_ceil a)
  refine ⟨t,Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos _),?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) htk).trans hn
  · apply (two_mono.monotone hprice).trans_eq
    rw [two_nat]
    unfold t
    rw [pow_succ]
    ring

end DirectedSteiner.Lower
