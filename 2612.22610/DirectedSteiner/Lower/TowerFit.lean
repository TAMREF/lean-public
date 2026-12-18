import DirectedSteiner.Lower.LineFit

/-! Fixed-field arithmetic for all message widths. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem tower_size {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (htd : t = Nat.clog 2 (16*(2*d+1))) :
    let m := (2^t)^d*t
    let M := (2^(2*t))^d*(2*t)
    let y := lg (lg (4*(m:ℝ)))
    1 ≤ y ∧ (t:ℝ) ≤ 8*y ∧ (lg (lg (4*(M:ℝ))))^2 ≤ 4*y^2 := by
  intro m M y
  have hm : (0:ℝ) < m := by unfold m; positivity
  have hM : (0:ℝ) < M := by unfold M; positivity
  have low (n : ℕ) (h : (0:ℝ) < n) : 2 ≤ lg (4*(n:ℝ)) := by
    apply (two_le (by positivity)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.mp h : 1 ≤ n)
    linarith
  have hy : 1 ≤ y := Encoding.log_one (low _ hm)
  have hd' : (d:ℝ) ≤ lg (4*(m:ℝ)) := by
    apply (two_le (by positivity)).mp
    rw [two_nat]
    have hd₂ : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hd₃ : 2^d ≤ m :=
      (Nat.pow_le_pow_left hd₂ d).trans (Nat.le_mul_of_pos_right _ ht)
    exact_mod_cast hd₃.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  have hm' : 0 < lg (4*(m:ℝ)) := by linarith only [low _ hm]
  refine ⟨hy,?_,?_⟩
  · have hx : lg ((16*(2*d+1):ℕ):ℝ) ≤ 6+y := by
      apply (le_two (by positivity)).mp
      unfold y
      rw [two_add,two_log hm',show (6:ℝ) = ↑(6:ℕ) by norm_num,two_nat]
      push_cast
      linarith only [hd',show (1:ℝ) ≤ d by exact_mod_cast hd]
    have h := SAT.clog_real (by omega : 1 < 16*(2*d+1))
    rw [htd]
    linarith only [h,hx,hy]
  · have hMm : 4*M ≤ 4*m*(4*m) := by
      unfold M m
      rw [mul_comm 2 t,pow_mul,← pow_mul (2^t),mul_comm 2 d,pow_mul]
      have h := Nat.mul_le_mul_left ((2^t)^d*((2^t)^d)*t) ht
      linarith only [h,Nat.zero_le ((2^t)^d*((2^t)^d)*t)]
    have hll : lg (4*(M:ℝ)) ≤ lg (4*(m:ℝ)) + lg (4*(m:ℝ)) := by
      apply (le_two (by positivity)).mp
      rw [two_add,two_log (by positivity)]
      exact_mod_cast hMm
    have hlg : lg (lg (4*(M:ℝ))) ≤ 1+y := by
      apply (le_two (by linarith only [low _ hM])).mp
      unfold y
      rw [two_add,two_one,two_log hm']
      linarith only [hll]
    have hlg' := Encoding.log_one (low _ hM)
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ lg (lg (4*(M:ℝ))))
      (hlg.trans (by linarith : 1+y ≤ 2*y)) 2).trans_eq (by ring)

private theorem tower_loss {d μ μ' t z : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hm : 1 ≤ μ) (hd' : d ≤ μ') :
    Fixed.loss d (2*t) μ z ≤ Fixed.loss d t μ' (4*μ*(z+1)) := by
  have hm' : 1 ≤ μ' := hd.trans hd'
  have h : d + 2*μ ≤ 3*μ*μ' := by
    have hdμ := hd'.trans (Nat.le_mul_of_pos_left μ' hm)
    have hμ := Nat.le_mul_of_pos_right μ hm'
    linarith only [hdμ,hμ]
  unfold Fixed.loss
  calc
    _ = 2+d*t + ((d+2*μ)*t + 4*μ*z*(t*(8*t))) := by ring
    _ ≤ 2+d*t + (3*μ*μ'*t + 4*μ*z*(μ'*t*(8*t))) := by
      have hitt := Nat.le_mul_of_pos_left t hm'
      gcongr
    _ ≤ _ := by
      have hmul := Nat.mul_le_mul_left (μ*μ'*t) ht
      linarith only [hmul,Nat.zero_le (μ*μ'*t),Nat.zero_le (μ'*t)]

private theorem tower_reader {B x y : ℝ} {t z : ℕ}
    (hb : 0 < B) (hy : 1 ≤ y) (ht : (t:ℝ) ≤ 8*y)
    (hx : x^2 ≤ 4*y^2) (hz : (z:ℝ) ≤ two (B*x^2)) :
    (↑(4*(2^t)^3*(z+1):ℕ):ℝ) ≤ two ((28+4*B)*y^2) := by
  have hu : 1 ≤ two (B*x^2) := by
    rw [← two_zero]
    exact two_mono.monotone (by positivity)
  have h : (z:ℝ) + 1 ≤ two 1 * two (B*x^2) := by rw [two_one]; linarith
  push_cast
  calc
    _ ≤ two 2 * (two t)^3 * (two 1 * two (B*x^2)) := by
      rw [show (2:ℝ) = ↑(2:ℕ) by norm_num,two_nat,two_nat]
      norm_num
      rw [two_one] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = two (2+(t:ℝ)*3+(1+B*x^2)) := by
      rw [two_pow,← two_add,← two_add,← two_add]
      norm_num
    _ ≤ _ := by
      apply two_mono.monotone
      nlinarith only [ht,hy,mul_le_mul_of_nonneg_left hx hb.le,
        mul_le_mul_of_nonneg_right hy (zero_le_one.trans hy)]

theorem tower_fit {B : ℝ} (hb : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p : ℕ in atTop,
      let d := 4*SAT.bits p
      let t := Nat.clog 2 (16*(2*d+1))
      let μ := (2^t)^3
      let l := 2*t
      let M := (2^l)^d*l
      ∀ z : ℕ, (z:ℝ) ≤ two (B * (lg (lg (4*(M:ℝ))))^2) →
        Fixed.loss d l μ z ≤ lineLoss A p ∧ 256 ≤ lineLoss A p ∧ 2*lineLoss A p ≤ p := by
  obtain ⟨A,ha,fit⟩ := line_fit (by positivity : 0 < 28+4*B)
  refine ⟨A,ha,?_⟩
  filter_upwards [fit,eventually_ge_atTop (65536:ℕ)] with p hp hp'
  intro d t μ l M z hz
  have hn : 16 ≤ SAT.bits p :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2^15 < 4*p)
  have hd : 1 ≤ d := by unfold d; omega
  have ht : 1 ≤ t := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 16*(2*d+1))
  have hL : SAT.bits 4 ≤ 2^(Nat.sqrt (Nat.sqrt (SAT.bits p))) :=
    (by decide : SAT.bits 4 ≤ 2^2).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)))
  have ht' : SAT.bits ((2*d+1)*4) = t := by
    unfold SAT.bits t
    congr 1
    ring
  obtain ⟨hy,hyt,hM⟩ := tower_size hd ht (by rfl)
  have hc := tower_reader hb hy hyt hM hz
  have h := hp 4 hL 4 (by decide) le_rfl
  dsimp only at h
  unfold d at ht'
  rw [ht'] at h
  obtain ⟨hl,hg,hg'⟩ := h (4*μ*(z+1)) hc
  have hm : 1 ≤ μ := Nat.one_le_pow _ _ (by positivity)
  exact ⟨(tower_loss (μ':=4*(2*d+1)) hd ht hm (by omega)).trans hl,hg,hg'⟩

end DirectedSteiner.Lower
