import DirectedSteiner.Lower.SeedCount
import DirectedSteiner.Fixed.CellBound

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def wireBits (n : ℕ) :=
  2 * (bitBudget n (rounds n) + 2 + 10*n*(1+(n+1)^cutoff n))

private theorem width_log {M : ℕ} (N : ℕ) (hM : 2 ≤ M) :
    (Nat.clog 2 (max N (SAT.bits M)):ℝ) + 4 ≤
      ((Nat.clog 2 N:ℝ)+8) * lg (lg (4*M)) := by
  let a := lg (4*(M:ℝ))
  have h : (2:ℝ) ≤ M := by exact_mod_cast hM
  have h4 : two 2 = 4 := by rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]; norm_num
  have ha : 2 ≤ a := by
    apply (two_le (by linarith : 0 < 4*(M:ℝ))).mp
    rw [h4]
    linarith
  have hl := Encoding.log_one ha
  have hb := SAT.bits_lower (show 0 < M by omega)
  have hc : (SAT.bits M:ℝ) ≤ 4*a :=
    (SAT.bits_log hM).trans (mul_le_mul_of_nonneg_left
      (log_mono (by positivity) (by linarith : (M:ℝ) ≤ 4*M)) (by norm_num))
  have hd : lg (SAT.bits M) ≤ 2 + lg a := by
    apply (log_mono (by positivity) hc).trans_eq
    rw [← h4]
    exact (Real.logb_mul (two_pos _).ne' (by linarith : a ≠ 0)).trans
      (congrArg (· + lg a) (log_two _))
  have he : (Nat.clog 2 (max N (SAT.bits M)):ℝ) ≤
      (Nat.clog 2 N:ℝ) + (Nat.clog 2 (SAT.bits M):ℝ) := by
    rcases le_total N (SAT.bits M) with hx|hx
    · rw [max_eq_right hx]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hx]
      exact le_add_of_nonneg_right (by positivity)
  have hj : (Nat.clog 2 N:ℝ) ≤ (Nat.clog 2 N:ℝ) * lg a :=
    le_mul_of_one_le_right (by positivity) hl
  change _ ≤ ((Nat.clog 2 N:ℝ)+8) * lg a
  linarith only [he,hj,hl,hd,SAT.clog_real hb]

theorem wire_bound (n : ℕ) : wireBits n ≤ 2^(2048*(Nat.clog 2 n + 4)^2) := by
  let j := Nat.clog 2 n
  let a := j + 4
  let L := 1024 * a^2
  have hn : n ≤ 2^j := Nat.le_pow_clog (by decide) _
  have ha : 2^a = 2^j * 16 := pow_add 2 j 4
  have hp : 0 < (2:ℕ)^j := by positivity
  have hm : 1 + 10*n^2 ≤ 2^(2*a) := by
    rw [show 2*a = j*2 + 8 by unfold a; omega,pow_add,pow_mul]
    have hs := Nat.pow_le_pow_left hn 2
    have hsq : 0 < ((2:ℕ)^j)^2 := by positivity
    omega
  have hbase : bitBudget n (rounds n) ≤ 2^L := by
    apply (Nat.mul_le_mul hn (Nat.pow_le_pow_left hm (rounds n))).trans
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change j + 2*(j+4)*(256*(j+1)) ≤ 1024*(j+4)^2
    ring_nf
    omega
  have hwire : 10*n*(1+(n+1)^cutoff n) ≤ 2^L := by
    have h1 : n+1 ≤ 2^a := by omega
    have h2 : 10*n ≤ 2^a := by omega
    have h3 : 1+(n+1)^cutoff n ≤ 2*(2^a)^cutoff n := by
      have h4 := Nat.pow_le_pow_left h1 (cutoff n)
      have h5 : 0 < ((2:ℕ)^a)^cutoff n := by positivity
      omega
    apply (Nat.mul_le_mul h2 h3).trans
    rw [← pow_mul,← pow_succ',← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change (j+4) + ((j+4)*(8*(j+4))+1) ≤ 1024*(j+4)^2
    ring_nf
    omega
  calc
    wireBits n ≤ 2^3 * 2^L := by
      have h : 0 < (2:ℕ)^L := by positivity
      unfold wireBits
      omega
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change 3 + 1024*(j+4)^2 ≤ 2048*(j+4)^2
      ring_nf
      omega

theorem choose_width (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
    ∃ n ≥ N, M ≤ 2^n ∧ (wireBits n : ℝ) ≤ two (C * Binary.Design.psiOne M) := by
  refine ⟨2048 * ((Nat.clog 2 N:ℝ)+8)^2,by positivity,?_⟩
  intro M hM
  let n := max N (SAT.bits M)
  have hn : SAT.bits M ≤ n := le_max_right ..
  refine ⟨n,le_max_left ..,((show M ≤ 4*M by omega).trans (SAT.order_lower M)).trans
    (Nat.pow_le_pow_right (by decide) hn),?_⟩
  apply (Nat.cast_le.mpr (wire_bound n)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat]
  apply two_mono.monotone
  push_cast
  unfold Binary.Design.psiOne
  rw [mul_assoc 2048,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (width_log N hM) 2) (by positivity)

end DirectedSteiner.Fixed.Odd.Construction
