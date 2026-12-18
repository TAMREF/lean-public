import DirectedSteiner.Models.Spectrum
import DirectedSteiner.Models.Kernel

/-! Section 15. The inverse character sum has the prescribed moments.
The signed kernel on low-weight frequencies certifies positivity on
squares of every function in the project's degree class. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity

variable {I : Type} [Fintype I] (a : Bits I → ℝ)

def density (x : Bits I) := ∑ v, a v * chi v x

set_option maxHeartbeats 1200000

theorem moment (v : Bits I) :
    (∑ x, density a x * chi v x) = a v * (Fintype.card (Bits I) : ℝ) := by
  simp only [density, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum, orthogonal, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

theorem positive {d : ℕ} (h₀ : a 0 = 1) (ha : ∀ v, |a v| ≤ 1)
    (h : ∀ v w z : Low I (d/2), a (v.val+w.val) ≠ 0 → a (w.val+z.val) ≠ 0 →
      a (v.val+z.val) = a (v.val+w.val) * a (w.val+z.val)) :
    Density (density a) d := by
  constructor
  · simpa [chi, sign, h₀] using moment a 0
  · intro x
    calc
      _ ≤ ∑ v, |a v * chi v x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Bits I, (1:ℝ) := by
        apply sum_le_sum
        intro v _
        have hsign : |chi v x| = 1 := by unfold chi sign; split <;> simp
        rw [abs_mul, hsign, mul_one]
        exact ha v
      _ = _ := by simp [Bits, ZMod.card]
  · intro f hf
    obtain ⟨c,hc⟩ := expansion hf
    have diag (v : Low I (d/2)) : a (v.val + v.val) = 1 := by
      have hn : -v.val = v.val := funext fun i => ZMod.neg_eq_self_mod_two (v.val i)
      rw [add_eq_zero_iff_eq_neg.mpr hn.symm, h₀]
    have hn := signed_kernel (fun v w : Low I (d/2) => a (v.val + w.val)) diag
      (fun v w => congrArg a (add_comm _ _)) h c
    refine (mul_nonneg hn (Nat.cast_nonneg (Fintype.card (Bits I)))).trans_eq ?_
    simp only [hc, sq, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [mul_assoc, ← moment a, Finset.mul_sum]
    exact sum_congr rfl fun x _ => by rw [chi_add]; ring

end DirectedSteiner.Models.Parity
