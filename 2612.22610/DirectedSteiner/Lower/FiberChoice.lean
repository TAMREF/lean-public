import DirectedSteiner.Lower.FiberVariance
import DirectedSteiner.Lower.FiberDet
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem weighted_count (b d : ℕ) :
    Fintype.card (Low b d) * 31^(b-d) ≤ 32^b := by
  let S := (univ : Finset (Low b d)).image Subtype.val
  have hc : S.card = Fintype.card (Low b d) := by
    unfold S
    rw [card_image_of_injective _ Subtype.val_injective,card_univ]
  have sub : S ⊆ (univ : Finset (Fin b)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  have he := prod_add (fun _ : Fin b => (1:ℕ)) (fun _ => 31) univ
  simp only [prod_const,one_mul,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,one_pow] at he
  calc
    _ = ∑ _ ∈ S, 31^(b-d) := by rw [sum_const,hc,smul_eq_mul]
    _ ≤ ∑ t ∈ S, 31^(b-t.card) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨u,_,rfl⟩ := mem_image.mp ht
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left u.property b)
    _ ≤ ∑ t ∈ (univ : Finset (Fin b)).powerset, 31^(b-t.card) :=
      sum_le_sum_of_subset sub
    _ = _ := he.symm

theorem small_subsets (hd : 128*d ≤ b) : (Fintype.card (Low b d))^4 ≤ 2^b := by
  have hconst : (32:ℕ)^128 ≤ 2^32 * 31^127 := by decide
  apply (Nat.pow_le_pow_iff_left (by decide : 32 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (31:ℕ)^((b-d)*128))
  calc
    _ = (Fintype.card (Low b d) * 31^(b-d))^128 := by
      rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ (32^b)^128 := Nat.pow_le_pow_left (weighted_count b d) _
    _ = (32^128)^b := by rw [← pow_mul,← pow_mul,mul_comm b 128]
    _ ≤ (2^32 * 31^127)^b := Nat.pow_le_pow_left hconst b
    _ = (2^b)^32 * 31^(127*b) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm 32 b]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem fiber_choice [NeZero m] (hd : 128*d ≤ b) (hm : m^4 < 2^b) :
    ∃ w : Key b m, ∀ r : ZMod m, (gram d w r).det ≠ 0 := by
  let H := Fintype.card (Low b d)
  have hsmall : m^2 * H^2 < 2^b := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul,sq ((2:ℕ)^b)]
    exact Nat.mul_lt_mul_of_lt_of_le hm (small_subsets hd) (by positivity)
  have hcoeff : (m:ℤ) * (m - 1 : ℤ) * (H:ℤ)^2 < (2:ℤ)^b := by
    have hbase : (m:ℤ) * (m-1 : ℤ) ≤ (m:ℤ)^2 := by linarith only [Int.natCast_nonneg m]
    exact (mul_le_mul_of_nonneg_right hbase (sq_nonneg _)).trans_lt (by exact_mod_cast hsmall)
  have hsum : (∑ w : Key b m, error d w) < ∑ _ : Key b m, (2:ℤ)^(2*b) := by
    have hcard : 0 < (Fintype.card (Key b m) : ℤ) := by exact_mod_cast Fintype.card_pos
    rw [fiber_variance,sum_const,card_univ,nsmul_eq_mul,mul_comm 2 b,pow_mul,sq ((2:ℤ)^b)]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right hcoeff (by positivity : 0 < (2:ℤ)^b)) hcard)
    unfold H
    ring
  obtain ⟨w,_,hw⟩ := exists_lt_of_sum_lt hsum
  exact ⟨w,det_nonzero hw⟩

end DirectedSteiner.Fixed.Odd.Construction
