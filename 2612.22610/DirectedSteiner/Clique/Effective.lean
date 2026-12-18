import DirectedSteiner.Clique.Gap

/-! The cutoff in Definition 1.2 is an input function. The composed
cutoff uses natural arithmetic only. It also covers the height multiplier
by using g(H) as an upper bound for its binary logarithm. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


structure Effective (ρ : ℕ → ℝ) (t : ℕ → ℕ) : Prop where
  one : ∀ n, 1 ≤ ρ n
  control : ∀ b, 0 < b → ∀ n, t b ≤ n → ρ n ≤ (n:ℝ)^((1:ℝ)/b)

def exponent (q : ℕ) := 4096 * degree * q^12
def transitions (q : ℕ) := 2*height q+1

def demand (q g : ℕ) := max (128*(height q+1)) (64*g)
def minBits (q g : ℕ) := max (side q^2) (64*q^12*demand q g)

def cutoff (t : ℕ → ℕ) (q g : ℕ) := max (t (exponent q)) (2^minBits q g)

variable {ρ : ℕ → ℝ} {t : ℕ → ℕ} {N q g n : ℕ}

theorem exponent_pos (hq : 3 ≤ q) : 0 < exponent q :=
  Nat.mul_pos (Nat.mul_pos (by decide) (show 0 < degree by decide)) (pow_pos (by omega) _)

theorem sufficient (hq : 3 ≤ q) (hN : q ≤ N) (hc : cutoff t q g ≤ N) :
    Large N q ∧ t (exponent q) ≤ N ∧ 128*(height q+1) ≤ blocks N q ∧
    64*g ≤ blocks N q := by
  obtain ⟨ht,he⟩ := max_le_iff.mp hc
  have hl : minBits q g ≤ bits N :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans (Nat.le_pow_clog (by decide) _))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
  have p : Large N q := ⟨hq,hN,h₁⟩
  have hp : 0 < 64*q^12 := by positivity
  exact ⟨p,ht,max_le_iff.mp (Nat.le_of_mul_le_mul_left (h₂.trans p.clwidth) hp)⟩

set_option exponentiation.threshold 4096 in
theorem ratio_bound (p : Large N q) (eff : Effective ρ t)
    (ht : t (exponent q) ≤ N) (hn : N ≤ n) (hu : n ≤ N^degree) :
    ρ n ≤ two ((blocks N q:ℝ)/64) := by
  have hb := exponent_pos p.min
  have hp : (0:ℝ) < exponent q := Nat.cast_pos.mpr hb
  have hs : (n:ℝ) ≤ two ((bits N:ℝ)*degree) := by
    rw [← two_pow,two_nat]
    exact_mod_cast (hu.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) degree))
  have hm : ((bits N:ℝ)*degree)*((1:ℝ)/exponent q) ≤ (blocks N q:ℝ)/64 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hp (by norm_num)]
    have hc : (bits N:ℝ) ≤ 64*(q:ℝ)^12*blocks N q := by exact_mod_cast p.clwidth
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg degree))
      (by norm_num : (0:ℝ) ≤ 64)).trans_eq
    rw [exponent]
    push_cast
    ring
  apply (eff.control _ hb n (ht.trans hn)).trans
  apply (Real.rpow_le_rpow (by positivity) hs (by positivity : (0:ℝ) ≤ 1/(exponent q:ℝ))).trans
  change ((2:ℝ)^((bits N:ℝ)*degree))^((1:ℝ)/exponent q) ≤ _
  rw [← Real.rpow_mul (by norm_num)]
  exact two_mono.monotone hm

theorem with_multiplier (p : Large N q) (eff : Effective ρ t)
    (ht : t (exponent q) ≤ N) (hn : N ≤ n) (hu : n ≤ N^degree)
    (hg : 64*g ≤ blocks N q) : g * ρ n ≤ two ((blocks N q:ℝ)/32) := by
  have h₁ : (g:ℝ) ≤ two ((blocks N q:ℝ)/64) := by
    have ha : (g:ℝ) ≤ two (g:ℝ) := by rw [two_nat]; exact_mod_cast (Nat.lt_two_pow_self (n:=g)).le
    have hb : (64:ℝ)*g ≤ blocks N q := by exact_mod_cast hg
    exact ha.trans (two_mono.monotone (by linarith))
  have h₂ : 0 ≤ ρ n := zero_le_one.trans (eff.one n)
  exact (mul_le_mul h₁ (ratio_bound p eff ht hn hu) h₂ (two_nonneg _)).trans_eq
    (by rw [← two_add]; congr 1; ring)

theorem transition_count (q : ℕ) : transitions q = q*(q-1)+1 := by rw [transitions,twice]

/-- The small branch enumerates all assignments to q positions. -/
theorem fallback (hc : N < cutoff t q g) :
    Fintype.card (Fin q → Fin N) ≤ cutoff t q g ^ q := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact Nat.pow_le_pow_left hc.le _

theorem overhead (K a n : ℕ) (hn : n ≤ N^degree) :
    K*n^a ≤ K*N^(degree*a) := by
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn a)

end DirectedSteiner.Clique
