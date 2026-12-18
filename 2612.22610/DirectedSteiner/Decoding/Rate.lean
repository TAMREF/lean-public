import DirectedSteiner.Tradeoff.Last

/-! Quantitative slack for the curve-based decoding reduction. -/
noncomputable section
open Filter
namespace DirectedSteiner.Decoding
open SAT Tradeoff

def psi (x : ℕ) := shape (lg (4*x))
def Product (B : Bounds) (θ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    B.time θ x * B.quality θ x ≤ C * (x:ℝ)^(1+θ) / two (10000000 * psi x)

set_option maxHeartbeats 2000000

private theorem compare_shape {s x : ℕ} (hs : 2 ≤ s) (hx : s ≤ x^2) :
    shape (bits s) ≤ 16 * psi x := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by nlinarith)
  let a := lg (4*x)
  have ha : 1 ≤ a := Encoding.log_one (by linarith)
  have ha' : 2 ≤ a := by
    apply (two_le (show 0 < 4*(x:ℝ) by linarith)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]; linarith
  have hl : 1 ≤ lg a := Encoding.log_one ha'
  have hu : lg s ≤ 2*a := by
    have hm : (s:ℝ) ≤ (4*(x:ℝ))^2 := by
      have : (s:ℝ) ≤ x^2 := by exact_mod_cast hx
      nlinarith
    apply (log_mono (by positivity) hm).trans_eq
    unfold a lg; rw [Real.logb_pow]; norm_num
  have hb : (bits s:ℝ) ≤ 8*a := by linarith [bits_log hs]
  have hv : 2 ≤ (bits s:ℝ) := by exact_mod_cast bits_lower (by omega : 0 < s)
  have h₁ : (bits s:ℝ)^((2:ℝ)/3) ≤ 4*a^((2:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,shape_cube (by positivity),shape_cube (by linarith)]
    exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)
  have h₂ : lg (bits s) ≤ 4*lg a := by
    apply (log_mono (by positivity) hb).trans
    have h8 : two 3 = 8 := by
      rw [show (3:ℝ) = 1+1+1 by norm_num, two_add,two_add,two_one]; norm_num
    rw [← h8]
    have hv : lg (two 3*a) = 3 + lg a :=
      (Real.logb_mul (two_pos _).ne' (by linarith : a ≠ 0)).trans
        (congrArg (· + lg a) (log_two _))
    rw [hv]
    linarith
  exact (mul_le_mul h₁ h₂ (by linarith [Encoding.log_one hv]) (by positivity)).trans_eq
    (show 4*a^((2:ℝ)/3)*(4*lg a) = 16*(a^((2:ℝ)/3)*lg a) by ring)

theorem rate (P : Saving) {B : Bounds} (H : Product B P.θ) :
    ∀ᶠ s : ℕ in atTop, ∀ x : ℕ, s ≤ x^2 →
      B.time P.θ x * B.quality P.θ x * (slack s:ℝ)^6 ≤ (x:ℝ)^P.beta := by
  obtain ⟨C,hC,h⟩ := H
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (x₀^2+2),slack_top.eventually (eventually_ge_atTop C)]
    with s hs hc x hx
  have hx' : x₀ ≤ x := by nlinarith
  have hs' : 2 ≤ s := by omega
  have hb : 1 ≤ shape (bits s) := by
    have hu : 2 ≤ (bits s:ℝ) := by exact_mod_cast bits_lower (by omega : 0 < s)
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
      (Encoding.log_one hu)
  have hd : C * (slack s:ℝ)^6 ≤ two (10000000 * psi x) := by
    apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (slack s:ℝ)^6)).trans
    rw [← pow_succ',slack,Nat.cast_pow,← pow_mul]
    apply (pow_le_pow_left₀ (by positivity) (sharp_overhead (by omega : 0 < s)) _).trans
    rw [two_pow]
    apply two_mono.monotone
    push_cast
    linarith only [hb,compare_shape hs' hx]
  apply (mul_le_mul_of_nonneg_right (hx₀ x hx') (by positivity : 0 ≤ (slack s:ℝ)^6)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (two_pos _),mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem subexp {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, bits s ≤ s / slack s ∧
      (10000 * ((s / slack s : ℕ) : ℝ)) ≤ δ * s := by
  filter_upwards [absorbed (p:=0) (q:=1) (r:=(2:ℕ)) (C:=1) (by positivity) (by norm_num),
    slack_top.eventually (eventually_ge_atTop (10000/δ)),eventually_gt_atTop (0:ℕ)]
    with s ha hb hs
  rw [Real.rpow_natCast,Real.rpow_zero,Real.rpow_one,one_mul,one_mul] at ha
  have hm : slack s ^ 2 ≤ s := by exact_mod_cast ha
  constructor
  · apply (Nat.le_div_iff_mul_le (slack_pos hs)).mpr
    exact (Nat.mul_le_mul_right _ ((bits_le s).trans (margin s))).trans (by rwa [← sq])
  · have h : (10000:ℝ) ≤ δ * slack s := (div_le_iff₀' hd).mp hb
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (↑(s / slack s):ℝ))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le s (slack s)) hd.le

end DirectedSteiner.Decoding
