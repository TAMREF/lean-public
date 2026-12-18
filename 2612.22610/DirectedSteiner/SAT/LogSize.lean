import DirectedSteiner.SAT.Work

/-! The two logarithmic inequalities of Theorem 10.3 with explicit
multipliers, uniform in the height and the number of samples. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


variable {s h U : ℕ}

theorem log_nat {x a : ℕ} (hx : 0 < x) (h : x ≤ 2^a) : lg x ≤ a := by
  apply (le_two (by exact_mod_cast hx : (0:ℝ)<x)).mp
  rw [two_nat]
  exact_mod_cast h

theorem block_bound (hh : 0 < h) (hs : h ≤ s) : (blocks s h:ℝ) ≤ 2*(s/h:ℝ) := by
  have hb : blocks s h * h ≤ 2*s :=
    (Nat.div_mul_le_self _ _).trans (by omega : s+h-1 ≤ 2*s)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast hb

theorem pay_volume (hs : 0 < s) : 402*volume s h U ≤ h*U*overhead s := by
  have hw := width_large hs
  have hm : 402 ≤ width s^3 := (show 402 ≤ 256^3 by decide).trans (Nat.pow_le_pow_left hw _)
  calc
    _ ≤ width s^3 * volume s h U := Nat.mul_le_mul_right _ hm
    _ = _ := by unfold volume overhead; ring

theorem log_work {n : ℕ} (hn : 0 < n) (hh : 0 < h) (hs : h ≤ s)
    (hN : n ≤ extent s h U ^ 201) :
    lg n ≤ 1206*(s/h:ℝ) + h*U*(overhead s:ℝ) := by
  rw [extent,← pow_mul] at hN
  apply (log_nat hn hN).trans
  have hv : 402*(volume s h U:ℝ) ≤ h*U*(overhead s:ℝ) := by
    exact_mod_cast pay_volume (h:=h) (U:=U) (hh.trans_le hs)
  push_cast
  linarith only [hv,block_bound hh hs]

set_option synthInstance.maxSize 1024
namespace Design

variable {s U h : ℕ} (B : Design s U)
variable (F : Formula s) (h : ℕ) [NeZero h]

theorem satbounds (hs : h ≤ s) :
    lg (Fintype.card (B.Sinks h)) ≤ h*U*(overhead s:ℝ) ∧
    max (lg (Fintype.card (B.Nodes₁ F h))) (lg (B.work F h)) ≤
      1206*(s/h:ℝ) + h*U*(overhead s:ℝ) := by
  have hh := NeZero.pos h
  have sp := hh.trans_le hs
  have hp := B.lower_extent sp hh
  have hn := (B.input_bound F h sp).trans (B.ports F h)
  have hk := B.tests_pos.trans_le (B.tests_le (h:=h) sp)
  constructor
  · apply (log_nat hk (B.sinks sp hh)).trans
    exact_mod_cast (Nat.mul_le_mul_right (volume s h U) (show 2 ≤ 402 by decide)).trans
      (pay_volume sp)
  · apply max_le
    · apply log_work (by omega) hh hs
      exact (B.unit_bound F h hs).trans (Nat.pow_le_pow_right (by omega) (by decide))
    · exact log_work (B.work_pos F h sp) hh hs (B.work_bound F h hs)

end Design
end DirectedSteiner.SAT
