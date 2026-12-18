import DirectedSteiner.Lower.CompactEstimate
import DirectedSteiner.Tradeoff.Target

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def shift (s : ℕ) := Nat.clog 2 (2 * bits s)
def margin (C s : ℕ) := two ((C:ℝ) * (shift s : ℝ)^2)

private theorem short_log : Tendsto (fun s : ℕ => lg (4*(s:ℝ))) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))

private theorem shift_bounds {s : ℕ} (hs : 4 ≤ s) :
    let x := lg (4*(s:ℝ))
    2 ≤ x ∧ lg s ≤ x ∧ x ≤ 2 * lg s ∧ 1 ≤ lg x ∧ lg x ≤ shift s ∧
      (shift s:ℝ) ≤ 5 * lg x := by
  intro x
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hl : 2 ≤ lg s := Encoding.log_input hs
  have hlo : lg s ≤ x := log_mono (by positivity) (by linarith only [hs'])
  have hx : 2 ≤ x := hl.trans hlo
  have hx' : 0 < x := by linarith only [hx]
  have hy : 1 ≤ lg x := Encoding.log_one hx
  have hu : x ≤ 2*lg s :=
    (log_mono (by positivity) (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _))).trans_eq
      ((Real.logb_mul (by positivity : (s:ℝ) ≠ 0) (by positivity : (s:ℝ) ≠ 0)).trans
        (show lg s + lg s = 2*lg s by ring))
  have hb : 2 ≤ bits s := bits_lower (by omega)
  refine ⟨hx,hlo,hu,hy,?_,?_⟩
  · apply (le_two hx').mp
    have h : x ≤ (bits s:ℝ) := by
      apply (le_two (by positivity : 0 < 4*(s:ℝ))).mp
      rw [two_nat]
      exact_mod_cast order_lower s
    apply h.trans
    rw [two_nat]
    exact_mod_cast ((show bits s ≤ 2*bits s by omega).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _))
  · have h : (↑(2*bits s:ℕ):ℝ) ≤ two (1+1+1+lg x) := by
      rw [two_add,two_add,two_add,two_one,two_log hx']
      push_cast
      linarith only [bits_log (show 2 ≤ s by omega),hlo]
    have hh := (le_two (by positivity : (0:ℝ) < ↑(2*bits s:ℕ))).mp h
    apply (clog_real (show 1 < 2*bits s by omega)).trans
    linarith only [hh,hy]

theorem short_margin (A : ℝ) (ha : 0 < A) :
    ∃ C : ℕ, 0 < C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ᶠ s : ℕ in atTop, (Lower.rapidLoss A s : ℝ) ≤ margin C s ∧
        margin C s ≤ two (B * Fixed.Binary.Design.psiOne s) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (A+1)
  have hC' : 0 < (C:ℝ) := by linarith only [hC,ha]
  refine ⟨C,Nat.cast_pos.mp hC',25*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ)] with s hs
  obtain ⟨_,_,_,hy,hy',hupper⟩ := shift_bounds hs
  let y := lg (lg (4*(s:ℝ)))
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  constructor
  · have hf : 1 ≤ two (A*y^2) := two_zero.symm.le.trans
      (two_mono.monotone (by positivity))
    have hceil := Nat.ceil_lt_add_one (two_nonneg (A*y^2))
    calc
      _ ≤ two (A*y^2) + 1 := hceil.le
      _ ≤ two (1 + A*y^2) := by rw [two_add,two_one]; linarith only [hf]
      _ ≤ two ((A+1)*y^2) := two_mono.monotone
        (by linarith only [one_le_pow₀ (n:=2) (show 1 ≤ y from hy)])
      _ ≤ _ := two_mono.monotone (mul_le_mul hC.le (pow_le_pow_left₀ hy₀ hy' 2)
        (sq_nonneg _) hC'.le)
  · apply two_mono.monotone
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hupper 2)
      hC'.le).trans_eq
    unfold Fixed.Binary.Design.psiOne
    ring

theorem margin_small (C : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, margin C s ≤ (s:ℝ)^δ := by
  let D := 25*(C:ℝ)+1
  have hD : 0 < D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop (4:ℕ),
    short_log.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=2)).bound
      (by positivity : 0 < δ/(2*D)))] with s hs h
  obtain ⟨hx,_,hu,_,_,hupper⟩ := shift_bounds hs
  let x := lg (4*(s:ℝ))
  change ‖(lg x)^2‖ ≤ δ/(2*D) * ‖x‖ at h
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg
    (show 0 ≤ x by linarith only [show 2 ≤ x from hx])] at h
  rw [← real_two (by positivity : 0 < (s:ℝ))]
  apply two_mono.monotone
  calc
    _ ≤ C*(5*lg x)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hupper _) (Nat.cast_nonneg C)
    _ = (25*C:ℝ)*(lg x)^2 := by ring
    _ ≤ D*(lg x)^2 := mul_le_mul_of_nonneg_right (by unfold D; linarith) (sq_nonneg _)
    _ ≤ D*(δ/(2*D) * (2*lg s)) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left hu (by positivity))) hD.le
    _ = _ := by field_simp

theorem margin_large {C : ℕ} (hc : 0 < C) {δ K : ℝ} (hd : 0 < δ) (hk : 0 < K) :
    ∀ᶠ s : ℕ in atTop, K * lg s ≤ (margin C s)^δ := by
  have ht : Tendsto (fun s : ℕ => lg (lg (4*(s:ℝ)))) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp short_log
  filter_upwards [eventually_ge_atTop (4:ℕ),ht.eventually (eventually_ge_atTop (lg K)),
    ht.eventually (eventually_ge_atTop (2/((C:ℝ)*δ)))] with s hs hk' h
  obtain ⟨hx,hl,_,hy,hy',_⟩ := shift_bounds hs
  let x := lg (4*(s:ℝ))
  let y := lg x
  have hx' : 0 < x := by linarith only [show 2 ≤ x from hx]
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  have hkx : K ≤ x := ((le_two hk).mpr hk').trans_eq (two_log hx')
  have h₂ : 2 ≤ (C:ℝ)*δ*y := (div_le_iff₀' (by positivity)).mp h
  calc
    _ ≤ x*x := mul_le_mul hkx hl (zero_le_two.trans (Encoding.log_input hs)) hx'.le
    _ = two (y+y) := by rw [two_add,show two y = x from two_log hx']
    _ ≤ two ((C:ℝ)*(shift s:ℝ)^2*δ) := by
      apply two_mono.monotone
      calc
        _ ≤ ((C:ℝ)*δ*y)*y := by linarith only [mul_le_mul_of_nonneg_right h₂ hy₀]
        _ = C*y^2*δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hy₀ hy' 2) (Nat.cast_nonneg C)) hd.le
    _ = _ := Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _

end DirectedSteiner.SAT.Short
