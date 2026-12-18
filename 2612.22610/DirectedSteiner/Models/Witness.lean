import DirectedSteiner.Models.Spectrum
import Mathlib.Data.Finset.SymmDiff

/-! Section 15. A small witness for a character is unique. Adding two
witnesses for adjacent pairs of low-weight frequencies still gives a
small witness because the middle frequency cancels. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity

variable {I R : Type} [Fintype I] {k d : ℕ}
    (A : R → Bits I) (b : R → ZMod 2)

def coeff (k : ℕ) (v : Bits I) : ℝ :=
  if h : ∃ T : Finset R, T.card ≤ k ∧ (∑ i ∈ T, A i) = v
  then sign (∑ i ∈ h.choose, b i) else 0

structure Spread (A : R → Bits I) (k d : ℕ) : Prop where
  distinct : ∀ T : Finset R, T.card ≤ 2*k → (∑ i ∈ T, A i) = 0 → T = ∅
  large : ∀ T : Finset R, k < T.card → T.card ≤ 2*k → d < weight (∑ i ∈ T, A i)

set_option maxHeartbeats 1200000
variable {A} (H : Spread A k d)
include H

omit H in
private theorem combine {M : Type} [AddCommGroup M] (hn : ∀ x : M, -x = x)
    (S T : Finset R) (f : R → M) :
    ∑ i ∈ symmDiff S T, f i = (∑ i ∈ S, f i) + ∑ i ∈ T, f i := by
  have h : symmDiff S T = (S ∪ T) \ (S ∩ T) := by
    ext i
    by_cases hi : i ∈ S <;> simp [mem_symmDiff,hi]
  rw [h,← sum_union_inter,← hn (∑ i ∈ S ∩ T, f i),← sub_eq_add_neg]
  exact eq_sub_of_add_eq (sum_sdiff (inter_subset_left.trans subset_union_left))

omit H in
private theorem size_diff {S T : Finset R} (hs : S.card ≤ k) (ht : T.card ≤ k) :
    (symmDiff S T).card ≤ 2*k := by
  rw [two_mul]
  exact (card_le_card symmDiff_subset_union).trans
    ((card_union_le _ _).trans (Nat.add_le_add hs ht))

omit H [Fintype I] in
private theorem negative (x : Bits I) : -x = x :=
  funext fun i => ZMod.neg_eq_self_mod_two (x i)

omit H [Fintype I] in
private theorem witness {v : Bits I} (hv : coeff A b k v ≠ 0) :
    ∃ T : Finset R, T.card ≤ k ∧ (∑ i ∈ T, A i) = v := by
  by_contra hn
  exact hv (dite_eq_right hn)

theorem prescribed {T : Finset R} (ht : T.card ≤ k) :
    coeff A b k (∑ i ∈ T, A i) = sign (∑ i ∈ T, b i) := by
  have hex : ∃ S : Finset R, S.card ≤ k ∧ (∑ i ∈ S, A i) = ∑ i ∈ T, A i := ⟨T,ht,rfl⟩
  have he : hex.choose = T := by
    apply symmDiff_eq_empty.mp
    apply H.distinct _ (size_diff hex.choose_spec.1 ht)
    rw [combine negative,add_eq_zero_iff_eq_neg,negative,hex.choose_spec.2]
  rw [coeff,dite_eq_left hex,he]

theorem closed (v w z : Low I (d/2))
    (h₁ : coeff A b k (v.val+w.val) ≠ 0) (h₂ : coeff A b k (w.val+z.val) ≠ 0) :
    coeff A b k (v.val+z.val) = coeff A b k (v.val+w.val) * coeff A b k (w.val+z.val) := by
  obtain ⟨S,hs,es⟩ := witness b h₁
  obtain ⟨T,ht,et⟩ := witness b h₂
  have he : (∑ i ∈ symmDiff S T, A i) = v.val + z.val := by
    have hw : w.val + w.val = 0 := add_eq_zero_iff_eq_neg.mpr (negative _).symm
    rw [combine negative,es,et,add_assoc,← add_assoc w.val,hw,zero_add]
  have hsmall : (symmDiff S T).card ≤ k := by
    by_contra! hlarge
    have h := H.large _ hlarge (size_diff hs ht)
    rw [he] at h
    apply h.not_ge
    have hsub : (univ.filter fun i => (v.val+z.val) i ≠ 0) ⊆
        (univ.filter fun i => v.val i ≠ 0) ∪ (univ.filter fun i => z.val i ≠ 0) := by
      intro i hi
      by_cases hv : v.val i = 0
      · simp [hv] at hi
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv⟩)
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add v.property z.property).trans (by omega)
  rw [← he,← es,← et,prescribed b H hsmall,prescribed b H hs,prescribed b H ht,
    combine ZMod.neg_eq_self_mod_two,sign_add]

end DirectedSteiner.Models.Parity
