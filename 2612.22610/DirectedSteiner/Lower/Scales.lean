import DirectedSteiner.Lower.Geometry

/-! Repetition count for the two-price graphs. For every fixed d,
the hypotheses are met uniformly once L ≥ p^(1+1/d). -/
noncomputable section
open Filter
namespace DirectedSteiner.Lower.Geometry
open SAT

def repeats (p L : ℕ) := L / (p * overhead (p*p*L))

set_option maxHeartbeats 4000000

private theorem overhead_power {r : ℕ} (hr : 0 < r) :
    ∀ᶠ s : ℕ in atTop, (overhead s)^r ≤ s := by
  filter_upwards [subpolynomial (show (0:ℝ) < 1/(r:ℝ) by positivity)] with s hs
  have h := pow_le_pow_left₀ (by positivity) hs r
  rw [← Real.rpow_mul_natCast (by positivity),one_div_mul_cancel (by positivity),
    Real.rpow_one] at h
  exact_mod_cast h

private theorem overhead_bits {p s : ℕ} (hp : 0 < p) (hs : p ≤ s) :
    16 * bits p ≤ overhead s := by
  have hw := width_large (hp.trans_le hs)
  have hb : bits p ≤ bits s := Nat.clog_mono_right _ (Nat.mul_le_mul_left _ hs)
  calc
    _ ≤ SAT.width s * SAT.width s := Nat.mul_le_mul (by omega) (hb.trans (bits_width _))
    _ = SAT.width s ^ 2 := (sq _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 10)

private theorem round_repeats {L r : ℕ} (hr : 0 < r) (hu : 4 ≤ L/r) :
    L ≤ 8 * (L/r/4) * r := by
  calc
    L ≤ L/r*r+r := (Nat.lt_div_mul_add hr).le
    _ = (L/r+1)*r := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem admissible {d : ℕ} (hd : 0 < d) :
    ∀ᶠ p : ℕ in atTop, ∀ L : ℕ, p^(d+1) ≤ L^d →
    let U := repeats p L
    16 * bits p ≤ U ∧ p * U * overhead (p*p*L) ≤ L ∧
    L ≤ 8 * (U/4) * p * overhead (p*p*L) ∧
    (overhead (p*p*L))^(2*d+2) ≤ L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (overhead_power (show 0 < (2*d+2)*3 by omega))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with p hn hp L hL
  let s := p*p*L
  have hpl : p ≤ L := (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.pow_le_pow_right hp (Nat.le_succ d)).trans hL)
  have hs : p ≤ s := (Nat.le_mul_of_pos_left _ hp).trans
    (Nat.le_mul_of_pos_right _ (hp.trans_le hpl))
  have hpow : (overhead s)^(2*d+2) ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul]
    exact (hN _ (hn.trans hs)).trans ((Nat.mul_le_mul_right L
      (Nat.mul_le_mul hpl hpl)).trans_eq (by ring))
  have hscale : p * (overhead s)^2 ≤ L := by
    apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero d)).mp
    rw [mul_pow,← pow_mul,show 2*(d+1) = 2*d+2 by ring,pow_succ L]
    exact Nat.mul_le_mul hL hpow
  have hb := overhead_bits hp hs
  have hb' := bits_lower hp
  have hr : 0 < p * overhead s := Nat.mul_pos hp (by omega)
  have hu : 16 * bits p ≤ repeats p L := by
    apply hb.trans
    apply (Nat.le_div_iff_mul_le hr).mpr
    exact (show overhead s * (p * overhead s) = p * (overhead s)^2 by ring).trans_le hscale
  refine ⟨hu,?_,?_,hpow⟩
  · rw [mul_comm p,mul_assoc]
    exact Nat.div_mul_le_self L (p * overhead s)
  · rw [mul_assoc]
    exact round_repeats hr (show 4 ≤ repeats p L by omega)

theorem polynomial_window {a d : ℕ} (hd : 0 < d) :
    ∀ᶠ p : ℕ in atTop, ∀ L : ℕ, p ≤ L → L ≤ p^a →
    (overhead (p*p*L))^d ≤ p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (overhead_power (show 0 < d*(2+a) by positivity))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with p hn hp L hpl hL
  have hs : p ≤ p*p*L := (Nat.le_mul_of_pos_left _ hp).trans
    (Nat.le_mul_of_pos_right _ (hp.trans_le hpl))
  apply (Nat.pow_le_pow_iff_left (show 2+a ≠ 0 by omega)).mp
  rw [← pow_mul,pow_add,sq p]
  exact (hN _ (hn.trans hs)).trans (Nat.mul_le_mul_left _ hL)

end DirectedSteiner.Lower.Geometry
