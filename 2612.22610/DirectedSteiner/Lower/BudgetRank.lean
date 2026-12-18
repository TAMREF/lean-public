import DirectedSteiner.Lower.Frontier

/-! Converting the formulation order bound to logarithmic units. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open SAT Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

theorem budget_rank {n S L C q : ℕ} (hn : 2 ≤ n) (hc : 0 < C)
    (hx : lg n ≤ 2*(C:ℝ)*L) (hr : (2^L)^q ≤ (S+1)^C) :
    (1/(24*(C:ℝ)^2)) * (↑(6*q:ℕ):ℝ) * lg n ≤ lg (max n S) := by
  rw [← Nat.cast_max]
  let M := max n S
  have hm : 2 ≤ M := hn.trans (le_max_left _ _)
  have hs : S+1 ≤ M^2 := by
    have hS : S ≤ M := le_max_right _ _
    have h2 := Nat.mul_le_mul_right M hm
    rw [sq]
    omega
  have hL : (L:ℝ)*q ≤ 2*(C:ℝ)*lg M := by
    have hpos : (0:ℝ) < M := by positivity
    have hp := hr.trans (Nat.pow_le_pow_left hs C)
    apply two_mono.le_iff_le.mp
    rw [← two_pow, two_nat, show 2*(C:ℝ)*lg M = lg M*↑(2:ℕ)*C by push_cast; ring,
      ← two_pow, ← two_pow, two_log hpos]
    exact_mod_cast hp
  calc
    _ ≤ (1/(24*(C:ℝ)^2)) * (↑(6*q:ℕ):ℝ) * (2*(C:ℝ)*L) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ((L:ℝ)*q)/(2*C) := by push_cast; field_simp; ring
    _ ≤ lg M := (div_le_iff₀' (by positivity)).mpr hL

end DirectedSteiner.Lower
