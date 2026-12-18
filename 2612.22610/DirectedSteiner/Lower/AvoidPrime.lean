import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Filter
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem primorial_growth :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) * Real.log 2 ≤ 2 * Real.log (primorial k) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := Chebyshev.isLittleO_psi_sub_theta_id.bound
    (show 0 < Real.log 2 / 2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_ge_atTop (7:ℕ)] with k hk hk'
  simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at hk
  have hgap := (le_abs_self _).trans hk
  have hp := Chebyshev.psi_ge_of_seven_le hk'
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at hgap
  linarith only [hp,hgap]

private theorem avoiding_dvd {a b D : ℕ}
    (h : ¬ ∃ p : ℕ, Nat.Prime p ∧ a < p ∧ p ≤ b ∧ ¬p ∣ D) :
    primorial b ∣ D * primorial a := by
  apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
  intro p hp
  obtain ⟨hb,ht⟩ := mem_filter.mp hp
  rcases le_or_gt p a with ha|ha
  · exact dvd_mul_of_dvd_right (ht.dvd_primorial_iff.mpr ha) _
  · apply dvd_mul_of_dvd_left
    by_contra hn
    exact h ⟨p,ht,ha,mem_range_succ_iff.mp hb,hn⟩

private theorem scale_separation (hn : 1 ≤ n) :
    2 * (2^(4*n) + 2*2^n) < 2^(10*n) := by
  have hle : 2^n ≤ 2^(4*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2^(4*n+3) ≤ 2^(10*n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hlt
  have hpos : 0 < 2^(4*n) := by positivity
  omega

theorem prime_avoiding :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ 2^(2^(4*n)) →
      ∃ p : ℕ, Nat.Prime p ∧ 2^n < p ∧ p ≤ 2^(10*n) ∧ ¬ p ∣ D := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp primorial_growth
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (1:ℕ)] with n hn hn'
  intro D hpos hD
  by_contra habs
  let M := 2^(10*n)
  let L := 2^(4*n) + 2*2^n
  have hM : k ≤ M :=
    hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hd : primorial M ≤ D * primorial (2^n) :=
    Nat.le_of_dvd (mul_pos hpos (primorial_pos _)) (avoiding_dvd habs)
  have hu : primorial M ≤ 2^L := by
    apply (hd.trans (Nat.mul_le_mul hD (primorial_le_four_pow _))).trans_eq
    rw [show 4^(2^n) = (2:ℕ)^(2*2^n) by rw [pow_mul]; rfl,← pow_add]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos M)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hlog
  have hl : (2:ℝ) * L < M := by exact_mod_cast scale_separation hn'
  have hlt := mul_lt_mul_of_pos_right hl (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [hlt,hlog,hk M hM]

end DirectedSteiner.Fixed.Odd.Construction
