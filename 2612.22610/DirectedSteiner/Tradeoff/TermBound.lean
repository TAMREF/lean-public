import DirectedSteiner.Tradeoff.Terminal

/-! Bounding each envelope at the common pair of dyadic sizes. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open Filter SAT

namespace Saving
variable {B : Bounds} {x : ℕ} {C c η γ : ℝ} (P : Saving)

theorem by_time (hx : 0 < x) (he : 0 ≤ η) (hc : 0 ≤ c) (ht : P.θ*c ≤ 1) :
    (lg (Bounds.kmax P.θ x))^c + x*(lg (Bounds.kmax P.θ x))^η ≤
      ((2:ℝ)^c+2^η)*(x:ℝ)^(1+P.θ*η) := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h := P.theta_pos
  rw [add_mul]
  apply add_le_add
  · exact (P.kpower hx hc).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx' (ht.trans (le_add_of_nonneg_right (by positivity))))
        (by positivity))
  · rw [Real.rpow_add (by positivity : (0:ℝ) < x),Real.rpow_one,mul_left_comm ((2:ℝ)^η)]
    exact mul_le_mul_of_nonneg_left (P.kpower hx he) (by positivity)

theorem by_ratio (hx : 0 < x) (hg : 0 ≤ γ)
    (hk : lg (1+lg (Bounds.kmax P.θ x)) ≤ 2*(x:ℝ)^P.ε) :
    (lg (Bounds.kmax P.θ x))^γ + lg (1+lg (Bounds.kmax P.θ x)) ≤
      ((2:ℝ)^γ+2)*(x:ℝ)^(P.θ*γ+P.ε) := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h := P.theta_pos
  rw [add_mul]
  exact add_le_add ((P.kpower hx hg).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx' (le_add_of_nonneg_right P.positive.le))
      (by positivity))) (hk.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx' (le_add_of_nonneg_left (by positivity)))
      (by norm_num)))

theorem by_terminals (hc : 0 < c) (he : 0 ≤ η) (hg : 0 ≤ γ) (ht : P.θ*c ≤ 1)
    (hs : 1+P.θ*η+(P.θ*γ+P.ε) ≤ P.beta-P.ε) (hb : B.ByTerminals c η γ) :
    B.Product P.θ P.ε := by
  obtain ⟨C,hC,h⟩ := hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨C*((2:ℝ)^c+2^η)*(C*((2:ℝ)^γ+2)),by positivity,?_⟩
  filter_upwards [P.iterated_log,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)]
    with x hx hn hp
  obtain ⟨hk,hm,_⟩ := P.coordinates hp
  obtain ⟨htime,hratio⟩ := hN (2^x) (hn.trans Nat.lt_two_pow_self.le) _ hk hm
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat,log_two] at htime
  have ht' : B.time P.θ x ≤ C*((2:ℝ)^c+2^η)*(x:ℝ)^(1+P.θ*η) := by
    rw [mul_assoc]
    exact htime.trans (mul_le_mul_of_nonneg_left (P.by_time hp he hc.le ht) hC.le)
  have hr : B.quality P.θ x ≤ C*((2:ℝ)^γ+2)*(x:ℝ)^(P.θ*γ+P.ε) := by
    rw [mul_assoc]
    exact hratio.trans (mul_le_mul_of_nonneg_left (P.by_ratio hp hg hx) hC.le)
  apply (mul_le_mul ht' hr (zero_le_one.trans (B.one ..)) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hs) (by positivity)

end Saving
end DirectedSteiner.Tradeoff
