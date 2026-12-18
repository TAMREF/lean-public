import DirectedSteiner.Lower.TwoPrices

/-! Selecting a multiple of six between the size and approximation exponents. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

private theorem absorb_power (A : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ L : ℕ in atTop, A*(L:ℝ)^a ≤ (L:ℝ)^b := by
  simpa only [Real.rpow_zero,mul_one] using
    Tradeoff.absorbed (C:=A) (r:=0) le_rfl h

private theorem exponent_room {θ γ : ℝ} (hg : 0 ≤ γ) (hs : θ < 1-γ) :
    ∃ d : ℕ, 0 < d ∧ θ*((d+1:ℕ):ℝ) < d ∧
      γ + θ + 1/((2*d+2:ℕ):ℝ) < 1 := by
  have ht : 0 < 1-γ-θ := by linarith
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(1-γ-θ))
  have hd' : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hu := (div_lt_iff₀ ht).mp hd
  refine ⟨d,by exact_mod_cast hd',?_,?_⟩
  · push_cast
    linarith only [hs,hg,hu,mul_nonneg hd'.le hg]
  · have hv : 1/((2*d+2:ℕ):ℝ) < 1-γ-θ := by
      apply (div_lt_iff₀ (by positivity)).mpr
      push_cast
      linarith only [hu,ht]
    linarith only [hv]

private theorem price_bound {C p L W k : ℕ} {B γ θ : ℝ}
    (hb : 0 < B) (hg : 0 ≤ γ) (hL : 0 < L) (hk : 0 < k)
    (hp : (p:ℝ) ≤ 12*(L:ℝ)^θ) (hw : W^k ≤ L)
    (h : ((B*(C:ℝ)^γ+2)*(C:ℝ)*12)*(L:ℝ)^(γ+θ+1/(k:ℝ)) ≤ (L:ℝ)^((1:ℝ))) :
    (B * ((C:ℝ)*L)^γ + 2) * (C*p*W:ℕ) ≤ (L:ℝ) := by
  have hw' : (W:ℝ) ≤ (L:ℝ)^(1/(k:ℝ)) := by
    have hpow : (W:ℝ)^(k:ℝ) ≤ L := by
      rw [Real.rpow_natCast]
      exact_mod_cast hw
    rw [one_div]
    exact (Real.rpow_rpow_inv (by positivity : (0:ℝ) ≤ W)
      (by positivity : (k:ℝ) ≠ 0)).symm.trans_le
        (Real.rpow_le_rpow (by positivity) hpow (by positivity))
  have hcost : B * ((C:ℝ)*L)^γ + 2 ≤ (B*(C:ℝ)^γ+2)*(L:ℝ)^γ := by
    rw [Real.mul_rpow (by positivity) (by positivity),add_mul,mul_assoc]
    exact add_le_add_right (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow (by exact_mod_cast hL) hg)) _
  rw [Real.rpow_one,Real.rpow_add (by positivity),Real.rpow_add (by positivity)] at h
  push_cast
  calc
    _ ≤ ((B*(C:ℝ)^γ+2)*(L:ℝ)^γ)*((C:ℝ)*(12*(L:ℝ)^θ)*(L:ℝ)^(1/(k:ℝ))) := by
      gcongr
    _ = ((B*(C:ℝ)^γ+2)*(C:ℝ)*12)*((L:ℝ)^γ*(L:ℝ)^θ*(L:ℝ)^(1/(k:ℝ))) := by ring
    _ ≤ _ := h

theorem balance_window {η γ B : ℝ} (he : 0 ≤ η) (hg : 0 ≤ γ)
    (hs : η + γ < 1) (hb : 0 < B) {C : ℕ} (hc : 0 < C) :
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∀ᶠ L : ℕ in atTop, ∃ q : ℕ, M ≤ q ∧
      let p := 6*q
      p^(d+1) ≤ L^d ∧
      C * B * ((C:ℝ)*L)^η < p ∧
      ∀ W : ℕ, W^(2*d+2) ≤ L →
        (B * ((C:ℝ)*L)^γ + 2) * (C*p*W:ℕ) ≤ (L:ℝ) := by
  obtain ⟨θ,hη,hθ⟩ := exists_between (show η < 1-γ by linarith)
  have ht : 0 < θ := he.trans_lt hη
  obtain ⟨d,hd,hfit,hprice⟩ := exponent_room hg hθ
  refine ⟨d,hd,fun M => ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),absorb_power (M:ℝ) ht,
    absorb_power ((12:ℝ)^(d+1)) hfit,absorb_power ((C:ℝ)*B*(C:ℝ)^η) hη,
    absorb_power ((B*(C:ℝ)^γ+2)*(C:ℝ)*12) hprice] with L hL hM hpow hlo hup
  let q := ⌈(L:ℝ)^θ⌉₊
  have hq : (L:ℝ)^θ ≤ q := Nat.le_ceil _
  have hl : 1 ≤ (L:ℝ)^θ := Real.one_le_rpow (by exact_mod_cast hL) ht.le
  have hp : ((6*q:ℕ):ℝ) ≤ 12*(L:ℝ)^θ := by
    have hu : (q:ℝ) ≤ 2*(L:ℝ)^θ := Tradeoff.round_up hl
    push_cast
    linarith only [hu]
  rw [Real.rpow_zero,mul_one] at hM
  refine ⟨q,Nat.cast_le.mp (hM.trans hq),?_,?_,?_⟩
  · rw [Real.rpow_mul_natCast (by positivity),Real.rpow_natCast,← mul_pow] at hpow
    exact_mod_cast (pow_le_pow_left₀ (by positivity) hp (d+1)).trans hpow
  · rw [Real.mul_rpow (by positivity) (by positivity),← mul_assoc]
    push_cast
    linarith only [hlo,hq,hl]
  · intro W hw
    exact price_bound hb hg hL (by omega : 0 < 2*d+2) hp hw hup

end DirectedSteiner.Lower
