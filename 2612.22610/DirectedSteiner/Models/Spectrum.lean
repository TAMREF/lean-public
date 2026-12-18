import DirectedSteiner.Models.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Section 15. Binary characters and the Fourier expansion of a sum
of local functions. A function determined by a set of coordinates has
zero Fourier coefficient outside that set. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity

def sign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

variable {I : Type} [Fintype I]

def weight (v : Bits I) := (univ.filter fun i => v i ≠ 0).card
def chi (v x : Bits I) := sign (∑ i, v i * x i)
abbrev Low (I : Type) [Fintype I] (k : ℕ) := {v : Bits I // weight v ≤ k}

set_option maxHeartbeats 1200000

private theorem chi_swap (x y : Bits I) : chi x y = chi y x := by
  simp only [chi,mul_comm]

private theorem chi_flip (v : Bits I) (i : I) (hi : v i ≠ 0) :
    chi v (fun j => if j = i then 1 else 0) = -1 := by
  simp [chi,mul_ite,sign,hi]

private theorem cancel_shift (g : Bits I → ℝ) (u : Bits I)
    (hu : ∀ x, g (x + u) = -g x) : ∑ x, g x = 0 := by
  have h : ∑ x, g (x + u) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight u) g
  simp_rw [hu,sum_neg_distrib] at h
  linarith

theorem sign_add (x y : ZMod 2) : sign (x+y) = sign x * sign y := by
  by_cases hx : x = 0
  · simp [sign,hx]
  by_cases hy : y = 0
  · simp [sign,hy]
  have h : x + y = 0 :=
    (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0) x y hx hy
  simp [sign,hx,hy,h]

theorem chi_add (v w x : Bits I) : chi (v+w) x = chi v x * chi w x := by
  simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,sign_add]

theorem orthogonal (v w : Bits I) :
    (∑ x, chi v x * chi w x) = if v = w then (Fintype.card (Bits I) : ℝ) else 0 := by
  have hn : -w = w := funext fun i => ZMod.neg_eq_self_mod_two (w i)
  have he : v + w = 0 ↔ v = w := by rw [add_eq_zero_iff_eq_neg,hn]
  simp_rw [← chi_add]
  split
  · rename_i h
    rw [he.mpr h]
    simp [chi,sign]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt he.mp h)
    let u : Bits I := fun j => if j = i then 1 else 0
    have hu : chi (v+w) u = -1 := chi_flip _ i hi
    apply cancel_shift _ u
    intro x
    rw [chi_swap,chi_add,chi_swap x,chi_swap u,hu,mul_neg_one]

theorem expansion {k : ℕ} {f : Bits I → ℝ} (hf : Degree k f) :
    ∃ c : Low I k → ℝ, ∀ x, f x = ∑ v, c v * chi v.val x := by
  let a (v : Bits I) := ∑ y, f y * chi v y
  have vanish (v : Bits I) (hv : ¬weight v ≤ k) : a v = 0 := by
    unfold a
    induction hf with
    | @localFn g s hs hg =>
      have h : ¬(univ.filter fun i => v i ≠ 0) ⊆ s :=
        fun hsub => hv ((card_le_card hsub).trans hs)
      obtain ⟨i,hi,hout⟩ := not_subset.mp h
      let u : Bits I := fun j => if j = i then 1 else 0
      have hu : chi v u = -1 := chi_flip v i (mem_filter.mp hi).2
      apply cancel_shift _ u
      intro y
      have hy : g (y+u) = g y := by
        apply hg
        intro j hj
        have hji : j ≠ i := fun he => hout (he ▸ hj)
        simp [u,hji]
      rw [hy,chi_swap v,chi_add,chi_swap y,chi_swap u,hu,mul_neg_one,mul_neg]
    | add _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply,add_mul,sum_add_distrib,ih₁,ih₂,add_zero]
  have inversion (x : Bits I) :
      ∑ v, a v * chi v x = f x * (Fintype.card (Bits I) : ℝ) := by
    have pair (y : Bits I) : (∑ v, chi v y * chi v x) =
        if y = x then (Fintype.card (Bits I) : ℝ) else 0 := by
      simp_rw [fun v => chi_swap v y,fun v => chi_swap v x]
      exact orthogonal y x
    simp only [a,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← Finset.mul_sum,pair,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have hcard : (Fintype.card (Bits I) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  refine ⟨fun v => a v.val / (Fintype.card (Bits I) : ℝ),fun x => ?_⟩
  have hlow : (∑ v : Low I k, a v.val * chi v.val x) = ∑ v, a v * chi v x := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro v hv
    rw [vanish v (fun h => hv ⟨⟨v,h⟩,rfl⟩),zero_mul]
  simp only [div_eq_mul_inv,mul_right_comm (a _) _ (chi _ x),← Finset.sum_mul]
  rw [hlow,inversion,mul_assoc,mul_inv_cancel₀ hcard,mul_one]

end DirectedSteiner.Models.Parity
