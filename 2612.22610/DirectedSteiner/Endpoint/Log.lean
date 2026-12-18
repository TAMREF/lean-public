import DirectedSteiner.Endpoint.Depth
import DirectedSteiner.SAT.Asymptotic

/-! The endpoint depth and the number of batches are each logarithmic in the number of terminals. Bounds are stated for log base two. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

def L (k : ℕ) := lg (2*(k:ℝ))

variable {k s : ℕ}

theorem log_large (hk : 2 ≤ k) : 2 ≤ L k := by
  have ht : (2:ℝ) ≤ k := by exact_mod_cast hk
  apply (two_le (by positivity : (0:ℝ) < 2*k)).mp
  rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]; linarith

theorem twice (hk : 2 ≤ k) : L k = 1+lg k := by
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold L lg
  rw [Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  exact congrArg (· + lg k) (show lg 2 = 1 by simpa using log_two 1)

theorem batches_L (hk : 2 ≤ k) : (batches k:ℝ) ≤ L k := by
  rw [twice hk]
  exact SAT.clog_real (by omega)

theorem depth_ge (hk : 2 ≤ k) : L k ≤ depth k := by
  have he : 2*k ≤ 2^depth k := by
    have hd := (depth_test (show 0 < k by omega)).mp (le_refl (depth k))
    apply le_of_mul_le_mul_right _ (show 0 < 2^depth k by positivity)
    exact hd.trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _)
  apply (le_two (by positivity : (0:ℝ) < 2*k)).mp
  rw [two_nat]
  exact_mod_cast he

theorem depth_le (hk : 2 ≤ k) : (depth k:ℝ) ≤ 4*L k := by
  have hd : depth k ≤ 2*batches (2*k) := by
    apply (depth_test (by omega : 0 < k)).mpr
    rw [pow_mul,pow_mul]
    refine (Nat.mul_le_mul_right _ (batches_cover (2*k))).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hc : (batches (2*k):ℝ) ≤ 1 + L k := by
    simpa [L,batches] using SAT.clog_real (show 1 < 2*k by omega)
  have he : (depth k:ℝ) ≤ 2*batches (2*k) := by exact_mod_cast hd
  linarith only [he,hc,log_large hk]

theorem factor_le (hk : 2 ≤ k) (hs : 0 < s) :
    ((groups k s:ℝ)+1)*batches k+1 ≤ 3*(groups k s:ℝ)*L k := by
  have hm : (1:ℝ) ≤ groups k s := by exact_mod_cast groups_pos (by omega : 0 < k) hs
  have ha := batches_L hk
  have hl := log_large hk
  have he := mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ groups k s + 1 by positivity)
  linarith only [he,mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ L k),hl]

theorem unit_group (hk : 2 ≤ k) :
    ((groups k 1:ℝ)+1)*batches k+1 ≤ 12*(L k)^2 ∧
    (48:ℝ)*2^1*groups k 1 ≤ 384*L k := by
  have he : groups k 1 = depth k := by simp [groups]
  have hl := log_large hk
  have hh := factor_le hk (show 0 < 1 by decide)
  rw [he] at hh ⊢
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_right (depth_le hk) (by linarith : 0 ≤ L k)]
  · linarith only [depth_le hk]

end DirectedSteiner.Rounding.Endpoint
