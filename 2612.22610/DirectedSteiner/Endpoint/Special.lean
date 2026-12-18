import DirectedSteiner.Endpoint.Log

/-! Grouping a fixed fraction of log log(2k) levels gives the two bounds of Theorem 12.4 with explicit constants. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {k : ℕ} {ε : ℝ}

def blockLength (k : ℕ) (ε : ℝ) := max 1 ⌊ε*lg (L k)⌋₊

theorem length_pos (k : ℕ) (ε : ℝ) : 0 < blockLength k ε := le_max_left 1 _

theorem loglog (hk : 2 ≤ k) : 1 ≤ lg (L k) := by
  have hl := log_large hk
  exact (two_le (by linarith : 0 < L k)).mp (two_one.trans_le hl)

theorem length_le (hk : 2 ≤ k) (hε : ε < 1) : blockLength k ε ≤ depth k := by
  have h := log_large hk
  apply max_le (depth_pos (by omega : 0 < k))
  have hh : lg (L k) ≤ depth k := by
    apply (le_two (by linarith : 0 < L k)).mp
    rw [two_nat]
    exact (depth_ge hk).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=depth k)).le)
  have hq := loglog hk
  by_cases he : 0 ≤ ε
  · have hl := Nat.floor_le (mul_nonneg he (show 0 ≤ lg (L k) by linarith))
    exact Nat.cast_le.mp (hl.trans ((mul_le_of_le_one_left (by linarith) hε.le).trans hh))
  · have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) (show 0 ≤ lg (L k) by linarith)
    rw [Nat.floor_of_nonpos hn]; exact Nat.zero_le _

theorem binary_length (hk : 2 ≤ k) (he : 0 < ε) :
    (2:ℝ)^blockLength k ε ≤ 2*(L k)^ε := by
  have hx : 0 < L k := by linarith [log_large hk]
  have h := loglog hk
  have hp : 0 ≤ ε*lg (L k) := mul_nonneg he.le (by linarith)
  have ha : (blockLength k ε:ℝ) ≤ 1+ε*lg (L k) := by
    rw [blockLength,Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (by linarith [Nat.floor_le hp])
  have hu := two_mono.monotone ha
  rw [two_nat,two_add,two_one,SAT.real_two hx] at hu
  exact hu

theorem grouped (hk : 2 ≤ k) (he : 0 < ε) (hε : ε < 1) :
    (groups k (blockLength k ε):ℝ) ≤ 16*L k / (ε*lg (L k)) := by
  have ht := loglog hk
  have hp : 0 < ε*lg (L k) := mul_pos he (by linarith)
  have hs : (1:ℝ) ≤ blockLength k ε := by exact_mod_cast length_pos k ε
  have hh : (⌊ε*lg (L k)⌋₊:ℝ) ≤ blockLength k ε := Nat.cast_le.mpr (le_max_right ..)
  have hd : ε*lg (L k) ≤ 2*blockLength k ε := by linarith [Nat.lt_floor_add_one (ε*lg (L k))]
  have hu : (blockLength k ε:ℝ)*groups k (blockLength k ε) ≤ 2*depth k := by
    exact_mod_cast blocks_le (length_le hk hε)
  rw [le_div_iff₀ hp]
  linarith only [hu,depth_le hk,mul_le_mul_of_nonneg_left hd
    (Nat.cast_nonneg (α:=ℝ) (groups k (blockLength k ε)))]

theorem fractional_group (hk : 2 ≤ k) (he : 0 < ε) (hε : ε < 1) :
    ((groups k (blockLength k ε):ℝ)+1)*batches k+1 ≤ 48*(L k)^2 / (ε*lg (L k)) ∧
    (48:ℝ)*2^blockLength k ε*groups k (blockLength k ε) ≤
      1536*(L k)^(1+ε) / (ε*lg (L k)) := by
  have h := grouped hk he hε
  have hx : 0 < L k := by linarith [log_large hk]
  constructor
  · apply (factor_le hk (length_pos k ε)).trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ 3)) hx.le).trans_eq (by ring)
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left (binary_length hk he)
      (by norm_num : (0:ℝ) ≤ 48)) h (by positivity) (by positivity)).trans_eq
    rw [Real.rpow_add hx,Real.rpow_one]
    ring

end DirectedSteiner.Rounding.Endpoint
