import DirectedSteiner.Lower.TestRows
import DirectedSteiner.Lower.EnvelopeOne

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem row_product {n : ℕ} (hn : 2 ≤ n) :
    rowSpace n * (1 + n + n*(n+1)) ≤ n^12 := by
  have hn₂ : 2*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hrow : rowSpace n ≤ n^6 := by
    calc
      _ ≤ 16*n^2 := by unfold rowSpace; omega
      _ ≤ n^4*n^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 4)
      _ = _ := (pow_add n 4 2).symm
  have hfactor : 1+n+n*(n+1) ≤ n^4 := by
    calc
      _ = (n+1)^2 := by ring
      _ ≤ (n^2)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := (pow_mul n 2 2).symm
  apply (Nat.mul_le_mul hrow hfactor).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

private theorem ratio_product {j k : ℝ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hu : j ≤ lg k / lg (lg (2*k))) :
    j ≤ lg k ∧ 0 ≤ lg (2 * (25 * j^3 * k^(j⁻¹))) ∧
    j * lg (2 * (25 * j^3 * k^(j⁻¹))) ≤ 10 * lg (2*k) := by
  have hk₀ : 0 < k := by linarith
  have hj₀ : 0 < j := by linarith
  have hl : 2 ≤ lg (2*k) := by
    apply (two_le (by positivity : 0 < 2*k)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith
  have hll := Encoding.log_one hl
  have hk' := log_mono hk₀ (show k ≤ 2*k by linarith)
  have hm := (le_div_iff₀ (by linarith : 0 < lg (lg (2*k)))).mp hu
  have hsmall := (le_mul_of_one_le_right hj₀.le hll).trans hm
  have hjl := (mul_le_mul_of_nonneg_left
    (log_mono hj₀ (hsmall.trans hk')) hj₀.le).trans hm
  have he : lg (2 * (25 * j^3 * k^(j⁻¹))) =
      lg 50 + 3*lg j + j⁻¹ * lg k := by
    rw [show 2 * (25 * j^3 * k^(j⁻¹)) = 50 * j^3 * k^(j⁻¹) by ring]
    unfold lg
    rw [Real.logb_mul (by positivity : 50*j^3 ≠ 0) (by positivity : k^(j⁻¹) ≠ 0),
      Real.logb_mul (by norm_num : (50:ℝ) ≠ 0) (by positivity : j^3 ≠ 0),
      Real.logb_pow,Real.logb_rpow_eq_mul_logb_of_pos hk₀]
    norm_num
  rw [he]
  refine ⟨hsmall,?_,?_⟩
  · have h₁ : 0 ≤ lg 50 := Real.logb_nonneg (by norm_num) (by norm_num)
    have h₂ : 0 ≤ lg j := Real.logb_nonneg (by norm_num) hj
    have h₃ : 0 ≤ lg k := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  · have hc : lg 50 ≤ 6 := by
      have hh : (50:ℝ) ≤ two (↑(6:ℕ)) := by rw [two_nat]; norm_num
      simpa using (le_two (by norm_num : (0:ℝ) < 50)).mp hh
    have hi : j * (j⁻¹ * lg k) = lg k := by rw [← mul_assoc,mul_inv_cancel₀ hj₀.ne',one_mul]
    linarith only [hi,hjl,hsmall,hk',mul_le_mul_of_nonneg_left hc hj₀.le]

theorem sequence_power {j a : ℕ} (hk : 2 ≤ G.terminals.card)
    (ha : a ≤ Fintype.card V) (hj : j ≤ batches G.terminals.card) :
    sequenceSpace G j a ≤ Fintype.card V ^ (j+12) := by
  have hn := hk.trans (card_le_univ _)
  apply (sequence_size ha hj).trans
  rw [add_comm j 12,pow_add]
  exact Nat.mul_le_mul_right _ (row_product hn)

theorem uniform_product {j : ℕ} (hk : 2 ≤ G.terminals.card) (hj : 0 < j)
    (hu : (j:ℝ) ≤ lg G.terminals.card / lg (lg (2*G.terminals.card))) :
    let n := (Fintype.card V:ℝ)
    let k := (G.terminals.card:ℝ)
    let m := sequenceSpace G j (batches G.terminals.card)
    let ρ := 25 * (j:ℝ)^3 * k^((j:ℝ)⁻¹)
    lg m * lg (2*ρ) ≤ 256 * lg n * lg (2*k) := by
  let n := Fintype.card V
  let k := G.terminals.card
  let m := sequenceSpace G j (batches k)
  let ρ := 25 * (j:ℝ)^3 * (k:ℝ)^((j:ℝ)⁻¹)
  change lg m * lg (2*ρ) ≤ 256 * lg n * lg (2*(k:ℝ))
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn : (2:ℝ) ≤ n := by exact_mod_cast hk.trans (card_le_univ G.terminals)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨hjk,hr,hjr⟩ := ratio_product hk' hj' hu
  have hb : j ≤ batches k := by
    have he : (k:ℝ) ≤ two (batches k) := by
      rw [two_nat]
      exact_mod_cast batches_cover k
    exact Nat.cast_le.mp (hjk.trans ((le_two (by linarith : (0:ℝ) < k)).mp he))
  have hm : 0 < (m:ℝ) := by
    unfold m sequenceSpace rowSpace
    positivity
  have hp : (m:ℝ) ≤ (n:ℝ)^(j+12) := by exact_mod_cast sequence_power hk (batches_le G) hb
  have hm' : lg m ≤ ((j:ℝ)+12)*lg n := by
    refine (log_mono hm hp).trans_eq ?_
    unfold lg
    rw [Real.logb_pow]
    push_cast
    rfl
  have hln : 0 ≤ lg n := Real.logb_nonneg (by norm_num) (by linarith)
  have hlk : 0 ≤ lg (2*(k:ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  calc
    _ ≤ (13*(j:ℝ))*lg n * lg (2*ρ) :=
      mul_le_mul_of_nonneg_right
        (hm'.trans (mul_le_mul_of_nonneg_right (by linarith only [hj']) hln)) hr
    _ = 13*lg n*((j:ℝ)*lg (2*ρ)) := by ring
    _ ≤ 13*lg n*(10*lg (2*(k:ℝ))) := mul_le_mul_of_nonneg_left hjr (by positivity)
    _ ≤ _ := by linarith only [mul_nonneg hln hlk]

end DirectedSteiner.Rounding.FiniteLP
