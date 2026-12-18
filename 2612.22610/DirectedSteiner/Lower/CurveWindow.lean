import DirectedSteiner.Lower.ShortMargin

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable (P : Tradeoff.Target) (C s : ℕ)

def scale := (s:ℝ)^P.p * margin C s
def height := ⌈(s:ℝ)^(1-P.p) / margin C s⌉₊
def samples := ⌈(s:ℝ)^(P.p*P.γ) * margin C s⌉₊

private theorem fit_curve (hs : 2 ≤ s) (hl : 8 * lg s ≤ margin C s)
    (hu : margin C s ≤ (s:ℝ)^(1-P.p)) :
    let h := height P C s
    let U := samples P C s
    1 ≤ h ∧ h ≤ s ∧ 0 < U ∧ 2*(bits s*2*U) ≤ order s ∧
      (h:ℝ)*U ≤ 4*(s:ℝ)^P.p ∧ (s:ℝ)/h ≤ scale P C s ∧ scale P C s ≤ s := by
  intro h U
  let a := (s:ℝ)^(1-P.p)
  let b := (s:ℝ)^(P.p*P.γ)
  let m := margin C s
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hs₀ : (0:ℝ) < s := by positivity
  have hb : 1 ≤ b := Real.one_le_rpow hs' P.growth
  have hm : 1 ≤ m := by
    have hx : 1 ≤ lg s := Encoding.log_one (by exact_mod_cast hs)
    change 1 ≤ margin C s
    linarith only [hl,hx]
  have hm' := zero_lt_one.trans_le hm
  have ham : 1 ≤ a/m := (one_le_div hm').mpr hu
  have hbm : 1 ≤ b*m := one_le_mul_of_one_le_of_one_le hb hm
  have hh : 0 < h := Nat.ceil_pos.mpr (zero_lt_one.trans_le ham)
  have hu' : 0 < U := Nat.ceil_pos.mpr (zero_lt_one.trans_le hbm)
  have hab : a*b = (s:ℝ)^P.p := by
    unfold a b
    rw [← Real.rpow_add hs₀,show 1-P.p+P.p*P.γ = P.p by linarith only [P.balance]]
  have hae : (s:ℝ)^P.p * a = s := by
    unfold a
    rw [← Real.rpow_add hs₀,add_sub_cancel,Real.rpow_one]
  refine ⟨hh,?_,hu',?_,?_,?_,?_⟩
  · apply Nat.ceil_le.mpr
    exact (div_le_self (by positivity : 0 ≤ a) hm).trans
      ((Real.rpow_le_rpow_of_exponent_le hs' (sub_le_self 1 P.pos.le)).trans_eq (Real.rpow_one _))
  · have hbits : 2*(bits s:ℝ) ≤ m := by
      change 2*(bits s:ℝ) ≤ margin C s
      linarith only [bits_log hs,hl]
    have hfit : (bits s:ℝ)*U ≤ s := by
      calc
        _ ≤ (bits s:ℝ)*(2*(b*m)) :=
          mul_le_mul_of_nonneg_left (Tradeoff.round_up hbm) (Nat.cast_nonneg _)
        _ = (2*(bits s:ℝ)*b)*m := by ring
        _ ≤ (a*b)*a := mul_le_mul (mul_le_mul_of_nonneg_right (hbits.trans hu)
          (zero_le_one.trans hb)) hu hm'.le (by positivity)
        _ = _ := by rw [hab,hae]
    have hv : bits s * U ≤ s := by exact_mod_cast hfit
    rw [show 2*(bits s*2*U) = 4*(bits s*U) by ring]
    exact (Nat.mul_le_mul_left _ hv).trans (order_lower s)
  · apply (mul_le_mul (Tradeoff.round_up ham) (Tradeoff.round_up hbm)
      (by positivity) (by positivity)).trans_eq
    rw [← hab]
    field_simp
    ring
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < h)]
    have hround : a / m ≤ h := Nat.le_ceil _
    calc
      _ = (s:ℝ)^P.p * a := hae.symm
      _ ≤ (s:ℝ)^P.p * ((h:ℝ)*m) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hm').mp hround) (by positivity)
      _ = scale P C s * h := by unfold scale m; ring
  · exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (s:ℝ)^P.p)).trans_eq hae

theorem curve_window (hc : 0 < C) :
    ∀ᶠ s : ℕ in atTop,
      let h := height P C s
      let U := samples P C s
      2 ≤ s ∧ 1 ≤ h ∧ h ≤ s ∧ 0 < U ∧ 2*(bits s*2*U) ≤ order s ∧
        (h:ℝ)*U ≤ 4*(s:ℝ)^P.p ∧ (s:ℝ)/h ≤ scale P C s ∧ scale P C s ≤ s := by
  filter_upwards [eventually_ge_atTop (2:ℕ),margin_small C (sub_pos.mpr P.below),
    margin_large hc (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 8)]
    with s hs hu hl
  rw [Real.rpow_one] at hl
  exact ⟨hs,fit_curve P C s hs hl hu⟩

end DirectedSteiner.SAT.Short
