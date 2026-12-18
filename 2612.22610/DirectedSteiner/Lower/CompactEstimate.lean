import DirectedSteiner.Lower.RapidSupply
import DirectedSteiner.Lower.OddShort

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def compactCost (s z : ℕ) := (SAT.bits s)^256 * (1+z)
def compactTable (s : ℕ) := 2^((SAT.bits s)^64)

private theorem lower_four_log {s : ℕ} (hs : 2 ≤ s) :
    2 ≤ lg (4*(s:ℝ)) := by
  apply (two_le (by positivity)).mp
  rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
  linarith only [show (2:ℝ) ≤ s by exact_mod_cast hs]

private theorem table_log {s M : ℕ} (hs : 2 ≤ s) (hm : 2 ≤ M)
    (hM : M ≤ compactTable s) :
    let y := lg (lg (4*(s:ℝ)))
    (SAT.bits s:ℝ) ≤ two (3*y) ∧ Fixed.Binary.Design.psiOne M ≤ 195^2 * y^2 := by
  intro y
  let x := lg (4*(s:ℝ))
  have hx : 2 ≤ x := lower_four_log hs
  have hy : 1 ≤ y := Encoding.log_one hx
  have hd : (SAT.bits s:ℝ) ≤ 4*x :=
    (SAT.bits_log hs).trans (mul_le_mul_of_nonneg_left
      (log_mono (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) s])) (by norm_num))
  have hx' : 4*x ≤ two (3*y) := by
    apply le_trans _ (two_mono.monotone (by linarith : 1+1+y ≤ 3*y))
    rw [two_add,two_add,two_one,show two y = x from two_log (by linarith : 0 < x)]
    norm_num
  refine ⟨hd.trans hx',?_⟩
  have hm' : lg (4*(M:ℝ)) ≤ 1+1 + (SAT.bits s:ℝ)^64 := by
    apply (le_two (by positivity)).mp
    rw [two_add,two_add,two_one,show (SAT.bits s:ℝ)^64 = ↑((SAT.bits s)^64:ℕ)
      from (Nat.cast_pow ..).symm,two_nat]
    norm_num
    exact_mod_cast hM
  have hu : lg (4*(M:ℝ)) ≤ (4*x)^65 := by
    have ha := pow_le_pow_left₀ (Nat.cast_nonneg (SAT.bits s)) hd 64
    have hb : 1 ≤ (4*x)^64 := one_le_pow₀ (by linarith)
    have hc := mul_le_mul_of_nonneg_right (by linarith : 3 ≤ 4*x)
      (by positivity : 0 ≤ (4*x)^64)
    rw [pow_succ']
    linarith only [hm',ha,hb,hc]
  have he : lg (lg (4*(M:ℝ))) ≤ 195*y := by
    apply (le_two (by linarith [lower_four_log hm] : 0 < lg (4*(M:ℝ)))).mp
    apply (hu.trans (pow_le_pow_left₀ (by positivity) hx' _)).trans_eq
    rw [two_pow]
    congr 1
    push_cast
    ring
  exact (pow_le_pow_left₀ (zero_le_one.trans (Encoding.log_one (lower_four_log hm))) he 2).trans_eq
    (mul_pow _ _ _)
theorem compact_estimate (B : ℝ) (hb : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ s M z : ℕ, 2 ≤ s → 2 ≤ M → M ≤ compactTable s →
      (z:ℝ) ≤ two (B * Fixed.Binary.Design.psiOne M) →
      compactCost s z ≤ rapidLoss A s := by
  refine ⟨769 + 195^2*B, by positivity, ?_⟩
  intro s M z hs hm hM hz
  let y := lg (lg (4*(s:ℝ)))
  have hy : 1 ≤ y := Encoding.log_one (lower_four_log hs)
  obtain ⟨hd,hψ⟩ := table_log hs hm hM
  have hz' : 1+(z:ℝ) ≤ two (1 + B * Fixed.Binary.Design.psiOne M) := by
    have hl : 1 ≤ two (B * Fixed.Binary.Design.psiOne M) := by
      rw [← two_zero]
      exact two_mono.monotone (mul_nonneg hb.le (sq_nonneg _))
    rw [two_add,two_one]
    linarith only [hl,hz]
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  unfold compactCost
  push_cast
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 256) hz'
    (by positivity) (pow_nonneg (two_nonneg _) _)).trans
  rw [two_pow,← two_add]
  apply two_mono.monotone
  push_cast
  change 3*y*256 + (1 + B * Fixed.Binary.Design.psiOne M) ≤ (769 + 195^2*B)*y^2
  change Fixed.Binary.Design.psiOne M ≤ 195^2 * y^2 at hψ
  linarith only [hy,le_self_pow₀ hy (by decide : (2:ℕ) ≠ 0),mul_le_mul_of_nonneg_left hψ hb.le]

theorem compact_small {A : ℝ} (hA : 0 < A) :
    ∀ᶠ p : ℕ in atTop, 1 ≤ rapidLoss A p ∧ 2*rapidLoss A p ≤ p := by
  have ht : Tendsto (fun p : ℕ => lg (4*(p:ℝ))) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  filter_upwards [ht.eventually (eventually_ge_atTop (8:ℝ)),eventually_ge_atTop (4:ℕ),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=2)).bound
      (by positivity : 0 < 1/(2*A)))] with p hx hp h
  refine ⟨Nat.ceil_pos.mpr (two_pos _),?_⟩
  let x := lg (4*(p:ℝ))
  change 8 ≤ x at hx
  change ‖(lg x)^2‖ ≤ 1/(2*A) * ‖x‖ at h
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by linarith : 0 ≤ x)] at h
  have hhi : A*(lg x)^2 ≤ x/2 := by
    apply (mul_le_mul_of_nonneg_left h hA.le).trans_eq
    field_simp
  have hle := two_mono.monotone (hhi.trans (by linarith : x/2 ≤ x-4))
  rw [two_sub,show two x = 4*(p:ℝ) from two_log (by positivity),
    show (4:ℝ) = ↑(4:ℕ) by norm_num,two_nat] at hle
  have hceil := Nat.ceil_lt_add_one (two_nonneg (A*(lg x)^2))
  have hp₄ : (4:ℝ) ≤ p := by exact_mod_cast hp
  change 2*⌈two (A*(lg x)^2)⌉₊ ≤ p
  exact_mod_cast (show 2*(↑⌈two (A*(lg x)^2)⌉₊:ℝ) ≤ p by linarith)

end DirectedSteiner.Lower
