import DirectedSteiner.Tradeoff.Uniform

/-! Corollary 11.3. Choose a small positive rational θ, then a still
smaller rational saving. All three exponents in the premise may be real. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open Filter SAT

namespace Bounds

def ByTerminals (B : Bounds) (c η γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ n →
    B.tau n k ≤ C*((lg k)^c + lg n * (lg k)^η) ∧
    B.lam n k ≤ C*((lg k)^γ + lg (1+lg k))

end Bounds

theorem small_fraction {a : ℝ} (ha : 0 < a) : ∃ t : ℝ, Fraction t ∧ 0 < t ∧ t < a := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  exact ⟨_,⟨1,n+1,by omega,by push_cast; field_simp⟩,by positivity,hn⟩

theorem saving {c η γ : ℝ} (hc : 0 < c) (he : 0 ≤ η) (hg : 0 ≤ γ) (hs : η+γ < 1) :
    ∃ P : Saving, Fraction P.θ ∧ Fraction P.ε ∧ P.θ*c ≤ 1 ∧
      1 + P.θ*η + (P.θ*γ + P.ε) ≤ P.beta-P.ε := by
  obtain ⟨t,ht,tp,tu⟩ := small_fraction (show 0 < 1/(1+c) by positivity)
  have h₀ := (lt_div_iff₀ (by positivity : 0 < 1+c)).mp tu
  have h₁ : 0 < t*(1-η-γ)/2 := half_pos (mul_pos tp (by linarith))
  obtain ⟨e,hq,hp,hu⟩ := small_fraction h₁
  let P : Saving := ⟨t,e,hp,by nlinarith,by nlinarith⟩
  refine ⟨P,ht,hq,show t*c ≤ 1 by linarith,?_⟩
  change 1+t*η+(t*γ+e) ≤ 1+t-e
  linarith

namespace Saving
variable (P : Saving) {x : ℕ}

theorem coordinates (hx : 0 < x) :
    2 ≤ Bounds.kmax P.θ x ∧ Bounds.kmax P.θ x ≤ 2^x ∧
    1 ≤ lg (Bounds.kmax P.θ x) ∧
    lg (Bounds.kmax P.θ x) ≤ 2*(x:ℝ)^P.θ ∧ lg (Bounds.kmax P.θ x) ≤ x := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hl := Real.one_le_rpow hx' P.theta_pos.le
  have hp : 0 < ⌈(x:ℝ)^P.θ⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hl)
  have hu : ⌈(x:ℝ)^P.θ⌉₊ ≤ x := Nat.ceil_le.mpr
    ((Real.rpow_le_rpow_of_exponent_le hx' P.one).trans_eq (Real.rpow_one _))
  have hn : 2 ≤ Bounds.kmax P.θ x := Nat.le_self_pow hp.ne' _
  refine ⟨hn,Nat.pow_le_pow_right (by decide) hu,Encoding.log_one (by exact_mod_cast hn),?_⟩
  rw [Bounds.kmax,Nat.cast_pow,Nat.cast_ofNat,← two_nat,log_two]
  exact ⟨round_up hl,Nat.cast_le.mpr hu⟩

theorem kpower (hx : 0 < x) {c : ℝ} (hc : 0 ≤ c) :
    (lg (Bounds.kmax P.θ x))^c ≤ (2:ℝ)^c*(x:ℝ)^(P.θ*c) := by
  obtain ⟨_,_,ha,hb,_⟩ := P.coordinates hx
  exact (Real.rpow_le_rpow (zero_le_one.trans ha) hb hc).trans_eq
    (by rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul (by positivity)])

theorem iterated_log :
    ∀ᶠ x : ℕ in atTop, lg (1+lg (Bounds.kmax P.θ x)) ≤ 2*(x:ℝ)^P.ε := by
  have he := (isLittleO_log_rpow_atTop P.positive).def (Real.log_pos (by norm_num : (1:ℝ)<2))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually he,
    eventually_gt_atTop (0:ℕ)] with x hy hx
  have h₁ : (1:ℝ) ≤ x := by exact_mod_cast hx
  obtain ⟨_,_,ha,_,hb⟩ := P.coordinates hx
  have hl : lg x ≤ (x:ℝ)^P.ε := by
    rw [lg,Real.logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),mul_comm]
    rw [Real.norm_of_nonneg (Real.log_nonneg h₁),Real.norm_of_nonneg
      (by positivity : 0 ≤ (x:ℝ)^P.ε)] at hy
    exact hy
  apply (log_mono (by linarith : 0 < 1+lg (Bounds.kmax P.θ x))
    (by linarith : 1+lg (Bounds.kmax P.θ x) ≤ 2*x)).trans
  have hm : lg (2*x) = 1 + lg x := by
    rw [lg,Real.logb_mul (by norm_num : (2:ℝ)≠0) (by positivity : (x:ℝ)≠0),
      Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    rfl
  rw [hm]
  linarith [Real.one_le_rpow h₁ P.positive.le]

end Saving
end DirectedSteiner.Tradeoff
