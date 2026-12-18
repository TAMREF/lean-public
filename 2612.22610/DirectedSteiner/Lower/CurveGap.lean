import DirectedSteiner.Lower.CurveWindow

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable (P : Tradeoff.Target) (C : ℕ)

private theorem curve_ratio {s : ℕ} {δ K : ℝ} (hd : 0 < δ) (hk : 0 < K)
    (hs : 2 ≤ s)
    (hlog : (2*K/δ) * lg s ≤ margin C s)
    (hpow : (2*K*(700:ℝ)^P.γ/δ) * lg s ≤ (margin C s)^(1-P.γ)) :
    K*((700 * scale P C s)^P.γ + lg s) ≤ δ * samples P C s := by
  let m := margin C s
  let a := (s:ℝ)^(P.p*P.γ)
  have hm : 0 < m := two_pos _
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ s by omega)) P.growth
  have hs' : 1 ≤ lg s := Encoding.log_one (by exact_mod_cast hs)
  have hu : a*m ≤ samples P C s := Nat.le_ceil _
  have hl : 2*K*lg s ≤ δ * samples P C s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm _ δ] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hm.le ha).trans hu) hd.le)
  have hb : 2*K*(700:ℝ)^P.γ ≤ δ*m^(1-P.γ) := by
    rw [mul_comm δ,← div_le_iff₀ hd]
    exact (le_mul_of_one_le_right (by positivity) hs').trans hpow
  have he : (700 * scale P C s)^P.γ = (700:ℝ)^P.γ * (a * m^P.γ) := by
    change (700 * ((s:ℝ)^P.p * m))^P.γ = _
    rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by positivity) hm.le,
      ← Real.rpow_mul (by positivity)]
  have ht : 2*K*(700 * scale P C s)^P.γ ≤ δ * samples P C s := by
    rw [he,← mul_assoc]
    calc
      _ ≤ δ*m^(1-P.γ) * (a*m^P.γ) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = δ * (a*m) := by
        rw [show δ*m^(1-P.γ) * (a*m^P.γ) = δ * (a*(m^(1-P.γ)*m^P.γ)) by ring,
          ← Real.rpow_add hm,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hd.le
  linarith only [hl,ht]

private theorem curve_strict {s : ℕ} {K ρ : ℝ} (hs : 2 ≤ s)
    (hh : height P C s ≤ s) (hu : 0 < samples P C s)
    (hb : (K+4)*((700 * scale P C s)^P.γ + lg s) ≤ (1/2:ℝ) * samples P C s)
    (hr : 1 ≤ ρ) (hl : lg ρ ≤ K*((700 * scale P C s)^P.γ + lg s)) :
    3*((height P C s:ℝ)+1)*ρ < 2^(samples P C s) := by
  have hx := Tradeoff.log_height (by omega : 0 < s) hh
  have hs' : 1 ≤ lg s := Encoding.log_one (by exact_mod_cast hs)
  have hm : 0 < margin C s := two_pos _
  have ha : 0 ≤ (700 * scale P C s)^P.γ := by unfold scale; positivity
  have hu' : (0:ℝ) < samples P C s := Nat.cast_pos.mpr hu
  have hgap : lg (3*((height P C s:ℝ)+1)) + lg ρ < (samples P C s:ℝ) := by
    linarith only [hb,hl,hx,hs',ha,hu']
  have he := two_mono hgap
  rw [two_add,two_log (by positivity),two_log (by linarith only [hr] : 0 < ρ),two_nat] at he
  exact he

theorem target_small (hc : 0 < C) {δ K : ℝ} (hd : 0 < δ) (hk : 0 < K) :
    ∀ᶠ s : ℕ in atTop,
      K*((700 * scale P C s)^P.γ + lg s) ≤ δ * samples P C s := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    margin_large hc (by norm_num : (0:ℝ) < 1) (by positivity : 0 < 2*K/δ),
    margin_large hc (sub_pos.mpr P.gamma_lt) (by positivity : 0 < 2*K*(700:ℝ)^P.γ/δ)]
    with s hs hlog hpow
  rw [Real.rpow_one] at hlog
  exact curve_ratio P C hd hk hs hlog hpow

theorem target_gap (hc : 0 < C) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ s : ℕ in atTop, ∀ ρ : ℝ, 1 ≤ ρ →
      lg ρ ≤ K*((700 * scale P C s)^P.γ + lg s) →
      3*((height P C s:ℝ)+1)*ρ < 2^(samples P C s) := by
  filter_upwards [curve_window P C hc,
    target_small P C hc (by norm_num : (0:ℝ) < 1/2) (by positivity : 0 < K+4)]
      with s hw hb ρ hr hl
  exact curve_strict P C hw.1 hw.2.2.1 hw.2.2.2.1 hb hr hl

end DirectedSteiner.SAT.Short
