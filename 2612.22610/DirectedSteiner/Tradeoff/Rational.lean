import DirectedSteiner.Tradeoff.Scale

/-! Exact integer comparisons for rational exponents. A fraction is given
by its numerator and a positive denominator, without a coprimality test. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


def Fraction (x : ℝ) := ∃ p q : ℕ, 0 < q ∧ x*q = p

namespace Fraction
variable {x y : ℝ}

theorem natural (n : ℕ) : Fraction n := ⟨n,1,by decide,by simp⟩

theorem add (hx : Fraction x) (hy : Fraction y) : Fraction (x+y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨c,d,hd,hc⟩ := hy
  refine ⟨a*d+c*b,b*d,by positivity,?_⟩
  push_cast
  rw [← ha,← hc]; ring

theorem sub (hx : Fraction x) (hy : Fraction y) (h : y ≤ x) : Fraction (x-y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨c,d,hd,hc⟩ := hy
  have he : (c:ℝ)*b ≤ a*d := by
    rw [← ha,← hc]
    calc
      _ = y*(b*d) := by ring
      _ ≤ x*(b*d) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  refine ⟨a*d-c*b,b*d,by positivity,?_⟩
  rw [Nat.cast_sub (by exact_mod_cast he : c*b ≤ a*d)]
  push_cast
  rw [← ha,← hc]; ring

theorem mul (hx : Fraction x) (hy : Fraction y) : Fraction (x*y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨c,d,hd,hc⟩ := hy
  refine ⟨a*c,b*d,by positivity,?_⟩
  push_cast
  rw [← ha,← hc]; ring

theorem inv (hx : Fraction x) (h : 0 < x) : Fraction (x⁻¹) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  have hp : (0:ℝ) < a := ha ▸ mul_pos h (Nat.cast_pos.mpr hb)
  exact ⟨b,a,Nat.cast_pos.mp hp,by rw [← ha,inv_mul_cancel_left₀ h.ne']⟩

theorem div (hx : Fraction x) (hy : Fraction y) (h : 0 < y) : Fraction (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)

theorem compare (hx : Fraction x) :
    ∃ p q : ℕ, 0 < q ∧ ∀ a b n : ℕ,
      ((a:ℝ) ≤ b*(n:ℝ)^x ↔ a^q ≤ b^q*n^p) ∧
      ((b:ℝ)*(n:ℝ)^x ≤ a ↔ b^q*n^p ≤ a^q) := by
  obtain ⟨p,q,hq,he⟩ := hx
  refine ⟨p,q,hq,fun a b n => ?_⟩
  have h : ((b:ℝ)*(n:ℝ)^x)^q = (b:ℝ)^q * (n:ℝ)^p := by
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),he,Real.rpow_natCast]
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ a)
      (by positivity : (0:ℝ) ≤ b*(n:ℝ)^x) hq.ne',h]
    norm_cast
  · rw [← pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ b*(n:ℝ)^x)
      (by positivity : (0:ℝ) ≤ a) hq.ne',h]
    norm_cast

theorem rounded (hx : Fraction x) :
    ∃ p q : ℕ, 0 < q ∧ ∀ a b n : ℕ, 0 < b →
      (a ≤ ⌊(n:ℝ)^x/b⌋₊ ↔ (a*b)^q ≤ n^p) ∧
      (⌈(b:ℝ)*(n:ℝ)^x⌉₊ ≤ a ↔ b^q*n^p ≤ a^q) ∧
      (0 < n → (⌈(a:ℝ)/(n:ℝ)^x⌉₊ ≤ b ↔ a^q ≤ b^q*n^p)) := by
  obtain ⟨p,q,hq,h⟩ := hx.compare
  refine ⟨p,q,hq,fun a b n hb => ?_⟩
  refine ⟨?_,Nat.ceil_le.trans (h a b n).2,fun hn => ?_⟩
  · rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
    simpa using (h (a*b) 1 n).1
  · rw [Nat.ceil_le,div_le_iff₀ (by positivity)]
    exact (h a b n).1

end Fraction

theorem Saving.rational (P : Saving) (ht : Fraction P.θ) (he : Fraction P.ε) :
    Fraction P.beta ∧ Fraction P.beta⁻¹ ∧ Fraction P.power := by
  have hb : Fraction P.beta := (show Fraction 1 by simpa using Fraction.natural 1).add ht
  exact ⟨hb,hb.inv P.beta_pos,(hb.sub he (sub_nonneg.mp P.saved_pos.le)).div hb P.beta_pos⟩

end DirectedSteiner.Tradeoff
