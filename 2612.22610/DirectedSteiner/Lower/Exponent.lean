import DirectedSteiner.Lower.Rank

/-! Section 16. Explicit power lower bound in the number of symbols,
including row-dependent routing overhead. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.RankBound
open Models

variable {n I : Type} [Fintype n] [Fintype I] {p d N : ℕ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem scale_choice {u z : ℕ} (hu : 0 < u) (hN : u * z^8 ≤ N) :
    ∃ t, z ≤ t ∧ u * t^8 ≤ N ∧ N < u * (t+1)^8 := by
  let fits := fun t : ℕ => u * t^8 ≤ N
  have cap (t : ℕ) (ht : fits t) : t ≤ N :=
    (Nat.le_self_pow (n := 8) (by decide) t).trans ((Nat.le_mul_of_pos_left _ hu).trans ht)
  let t := Nat.findGreatest fits N
  refine ⟨t, Nat.le_findGreatest (cap z hN) hN, Nat.findGreatest_spec (P := fits) (cap z hN) hN, ?_⟩
  by_contra! hn
  exact Nat.findGreatest_is_greatest (P := fits) (Nat.lt_succ_self t) (cap _ hn) hn

private theorem remove_loss {α t M r : ℝ} (h : 1 ≤ α*t) (hM : 0 ≤ M)
    (hb : α^2 * M ≤ r) : M ≤ t^2 * r := by
  calc
    _ ≤ (α*t)^2 * M := le_mul_of_one_le_left hM (one_le_pow₀ h)
    _ = t^2 * (α^2 * M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg t)

/-- Bernoulli's inequality yields a factor t every t³ steps. The
remaining three factors of t absorb the normalization and constant. -/
private theorem large_power {t h : ℕ} {α r : ℝ} (ht : 65536 ≤ t) (hh : h ≤ t)
    (ha : 0 < α) (hl : 1 ≤ α*t) (hr : 0 ≤ r)
    (hb : α^2 * (1+α/16)^(2*t^4) ≤ 100*r) : (t:ℝ)^h ≤ r := by
  have ht' : 65536 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hbase : (t:ℝ) ≤ (1+α/16)^(t^3) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ α/16) (t^3))
    rw [Nat.cast_pow]
    have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))
    have h2 := mul_le_mul_of_nonneg_right (show 16 ≤ (t:ℝ) by linarith) ht0.le
    linarith
  have hexp : t^3 * (h+3) ≤ 2*t^4 := by
    calc
      _ ≤ t^3 * (2*t) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (pow_pos ht0 3)
  calc
    _ = (t:ℝ)^(h+3) := (pow_add ..).symm
    _ ≤ ((1+α/16)^(t^3))^(h+3) := pow_le_pow_left₀ ht0.le hbase _
    _ = (1+α/16)^(t^3 * (h+3)) := (pow_mul ..).symm
    _ ≤ (1+α/16)^(2*t^4) := pow_le_pow_right₀ (by linarith) hexp
    _ ≤ (t:ℝ)^2 * (100*r) := remove_loss hl (by positivity) hb
    _ = r * (t:ℝ)^2 * 100 := by ring
    _ ≤ r * (t:ℝ)^2 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The second alternative costs at most t^(4+5h). Since h ≥ 2, the
factor t^(8h) on the other side still gives a rank bound of t^h. -/
private theorem small_error {t h u : ℕ} {α r : ℝ} (ht : 65536 ≤ t) (hh : 2 ≤ h)
    (hu : u ≤ t) (hu' : 2^u ≤ t) (hl : 1 ≤ α*t) (hr : 0 ≤ r)
    (hb : α^2 * ((t:ℝ)^8)^h ≤ 65536*r*2^u * ((t:ℝ)^4*u)^h) : (t:ℝ)^h ≤ r := by
  have ht' : 65536 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have h1 : (u:ℝ) ≤ t := by exact_mod_cast hu
  have h2 : (2:ℝ)^u ≤ t := by exact_mod_cast hu'
  apply le_of_mul_le_mul_right _ (pow_pos ht0 (4+5*h))
  calc
    _ = (t:ℝ)^(h+(4+5*h)) := (pow_add ..).symm
    _ ≤ (t:ℝ)^(8*h) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = ((t:ℝ)^8)^h := pow_mul ..
    _ ≤ (t:ℝ)^2 * (65536*r*2^u * ((t:ℝ)^4*u)^h) := remove_loss hl (by positivity) hb
    _ ≤ (t:ℝ)^2 * ((t:ℝ)*r*t * ((t:ℝ)^4*t)^h) := by gcongr
    _ = r * (t:ℝ)^(4+5*h) := by rw [pow_add, pow_mul]; ring

/-- Maximality of t implies N ≤ t^10, including the unused symbols. -/
private theorem symbols_bound {u t r : ℕ} (ht : 65536 ≤ t) (hu : u ≤ t)
    (hN : N < u * (t+1)^8) (hr : t^(d/2+1) ≤ r) : N^d ≤ r^20 := by
  have hN' : N ≤ t^10 := by
    calc
      _ ≤ u*(t+1)^8 := hN.le
      _ ≤ t*(2*t)^8 := Nat.mul_le_mul hu (Nat.pow_le_pow_left (by omega) _)
      _ = 2^8 * t^9 := by ring
      _ ≤ t * t^9 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ (t^10)^d := Nat.pow_le_pow_left hN' d
    _ = t^(10*d) := (pow_mul ..).symm
    _ ≤ t^((d/2+1)*20) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (t^(d/2+1))^20 := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left hr 20

private theorem parameter_bounds {u t : ℕ} {Γ : ℝ} (hp : 0 < p) (hg : 2 ≤ Γ)
    (ht : ⌈2 * (p:ℝ) * (Γ-1) * 2^u⌉₊ ≤ t) :
    let α := 1 / (2 * (p:ℝ) * (Γ-1) * 2^u)
    0 < α ∧ 1 ≤ α*t ∧ 2^u ≤ t ∧ u ≤ t := by
  intro α
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p from hp)
  have hg' : 1 ≤ Γ-1 := by linarith
  have hprod : 1 ≤ 2 * (p:ℝ) * (Γ-1) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hp') hg'
  have den : 0 < 2 * (p:ℝ) * (Γ-1) * 2^u :=
    mul_pos (zero_lt_one.trans_le hprod) (by positivity)
  have hbound := Nat.ceil_le.mp ht
  have htwo : 2^u ≤ t := by
    have hl : (2:ℝ)^u ≤ t := (le_mul_of_one_le_left (by positivity) hprod).trans hbound
    exact_mod_cast hl
  refine ⟨one_div_pos.mpr den, ?_, htwo, Nat.lt_two_pow_self.le.trans htwo⟩
  unfold α
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ den, one_mul]
  exact hbound

theorem power_lower (S : Blocks I p d) (hp : 0 < p) (hc : ∀ x, 3 ≤ S.count x)
    (hd : 2 ≤ d) (hu : d ≤ Fintype.card I) {Γ : ℝ} (hg : 2 ≤ Γ)
    (hN : Fintype.card I *
      (max 65536 ⌈2 * (p:ℝ) * (Γ-1) * 2^Fintype.card I⌉₊)^8 ≤ N)
    (Δ : (I ↪ Fin N) → ℝ) (hΔ : ∀ e, 0 ≤ Δ e ∧ Δ e ≤ 1)
    (R : (I ↪ Fin N) → Mat n) (B : Bits (Fin N) → Mat n)
    (hr : ∀ e, (R e).PosSemidef) (hb : ∀ y, (B y).PosSemidef)
    (he : ∀ e y, (R e * B y).trace = S.slack Γ (Δ e) (y ∘ e)) :
    N^d ≤ (Fintype.card n)^20 := by
  obtain ⟨t,hz,hfit,hmax⟩ := scale_choice (by omega : 0 < Fintype.card I) hN
  obtain ⟨ht,hceil⟩ := max_le_iff.mp hz
  obtain ⟨ha,hl,hpow,ht'⟩ := parameter_bounds hp hg hceil
  refine symbols_bound ht ht' hmax ?_
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  have htp : 0 < t := by omega
  have H := quantitative S hp hc (pow_pos htp _) hfit hg Δ hΔ R B hr hb he (t^4)
  dsimp only at H
  rcases H with h|h
  · exact large_power ht (by omega) ha hl (Nat.cast_nonneg _) h
  · rw [Nat.cast_pow, Nat.cast_pow] at h
    exact small_error ht (by omega) ht' hpow hl (Nat.cast_nonneg _) h

end DirectedSteiner.Lower.RankBound
