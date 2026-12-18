import DirectedSteiner.Models.Density
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real



/-! Section 20. A large set of strings contains every pattern on a large
subset of coordinates. The same bound gives the menu and probability
estimates, for arbitrary finite independent randomization. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models

variable {I : Type} {N M b : ℕ}

def ones [Fintype I] (x : Bits I) : Finset I := univ.filter fun i => x i ≠ 0

private theorem binary {x y : ZMod 2} (he : x ≠ 0 ↔ y ≠ 0) : x = y := by
  apply ZMod.val_injective
  have zero (a : ZMod 2) : a.val = 0 ↔ a = 0 := ⟨fun h => ZMod.val_injective 2 (h.trans ZMod.val_zero.symm),by rintro rfl; simp⟩
  have e : x.val ≠ 0 ↔ y.val ≠ 0 := by simpa only [Ne,zero] using he
  have := ZMod.val_lt x
  have := ZMod.val_lt y
  omega

theorem ones_inj [Fintype I] : Function.Injective (@ones I _) := by
  intro x y h
  funext i
  apply binary
  simpa [ones] using show i ∈ ones x ↔ i ∈ ones y by rw [h]

private theorem small_sets (hN : 2 ≤ N) (M : ℕ) :
    ∑ k ∈ range M, N.choose k ≤ N ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ ≤ N ^ m + N ^ m := Nat.add_le_add ih (Nat.choose_le_pow N m)
      _ = N ^ m * 2 := (Nat.mul_two _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hN

theorem sauer (U : Finset (Bits (Fin N))) (hN : 2 ≤ N) (hM : 0 < M)
    (h : N ^ M < U.card) :
    ∃ s : Finset (Fin N), s.card = M ∧ (U.image ones).Shatters s := by
  let A := U.image ones
  have hv : M ≤ A.vcDim := by
    by_contra! hv
    apply h.not_ge
    calc
      U.card = A.card := (card_image_of_injective U ones_inj).symm
      _ ≤ A.shatterer.card := card_le_card_shatterer _
      _ ≤ ∑ k ∈ Iic A.vcDim, N.choose k := by
        simpa only [Fintype.card_fin] using (card_shatterer_le_sum_vcDim (𝒜 := A))
      _ ≤ ∑ k ∈ range M, N.choose k := by
        apply sum_le_sum_of_subset
        exact fun k hk => mem_range.mpr ((mem_Iic.mp hk).trans_lt hv)
      _ ≤ _ := small_sets hN M
  obtain ⟨s,hs,hm⟩ := (Finset.le_sup_iff (show (⊥ : ℕ) < M from hM)).mp hv
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq hm
  exact ⟨t,hc,(mem_shatterer.mp hs).mono_right ht⟩

/-- A right inverse of coordinate restriction, with values in the
successful family. There is no requirement on the other bits. -/
theorem shattered (U : Finset (Bits (Fin N))) (hN : 2 ≤ N) (hM : 0 < M)
    (h : N ^ M < U.card) :
    ∃ (e : Fin M ↪ Fin N) (ext : Bits (Fin M) → Bits (Fin N)),
      (∀ y, ext y ∈ U) ∧ (∀ y i, ext y (e i) = y i) := by
  obtain ⟨s,hc,hs⟩ := sauer U hN hM h
  let a := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = M by rw [Fintype.card_coe,hc])).symm
  let e : Fin M ↪ Fin N := ⟨fun i => (a i).1,Subtype.val_injective.comp a.injective⟩
  have exists_ext (y : Bits (Fin M)) : ∃ x ∈ U, ∀ i, x (e i) = y i := by
    have sub : (ones y).map e ⊆ s := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact (a j).2
    obtain ⟨t,ht,he⟩ := hs sub
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    refine ⟨x,hx,fun i => binary ?_⟩
    have hi : e i ∈ s := (a i).2
    have hmem : e i ∈ s ∩ ones x ↔ e i ∈ (ones y).map e := by rw [he]
    simpa [hi,ones] using hmem
  choose ext hm he using exists_ext
  exact ⟨e,ext,hm,he⟩

theorem few_strings (U : Finset (Bits (Fin N))) (hN : 2 ≤ N) (hM : 0 < M)
    (h : ∀ (e : Fin M ↪ Fin N) (ext : Bits (Fin M) → Bits (Fin N)),
      (∀ y, ext y ∈ U) → (∀ y i, ext y (e i) = y i) → False) : U.card ≤ N ^ M := by
  by_contra! hc
  obtain ⟨e,ext,hm,he⟩ := shattered U hN hM hc
  exact h e ext hm he

abbrev Strings (N : ℕ) := Bits (Fin N)

theorem strings_card (N : ℕ) : Fintype.card (Strings N) = 2 ^ N := by
  simp [Strings,Bits,ZMod.card]

/-- Counting even overlapping success sets of a menu. -/
theorem menu {R : ℝ} (success : Strings b → Finset (Strings N))
    (h : ∀ j, ((success j).card : ℝ) ≤ (2 : ℝ)^R)
    (cover : ∀ x, ∃ j, x ∈ success j) : (N : ℝ) - R ≤ b := by
  have hs : (univ : Finset (Strings N)) ⊆ univ.biUnion success :=
    fun x _ => let ⟨j,hj⟩ := cover x; mem_biUnion.mpr ⟨j,mem_univ j,hj⟩
  have hc := (card_le_card hs).trans card_biUnion_le
  rw [card_univ,strings_card] at hc
  have he : (2 : ℝ)^(N : ℝ) ≤ (2 : ℝ)^((b : ℝ)+R) := by
    rw [Real.rpow_natCast,Real.rpow_add (by norm_num : (0 : ℝ) < 2),Real.rpow_natCast]
    calc
      _ ≤ ∑ j, ((success j).card : ℝ) := by exact_mod_cast hc
      _ ≤ ∑ _j : Strings b, (2 : ℝ)^R := sum_le_sum fun j _ => h j
      _ = _ := by simp
  exact sub_le_iff_le_add.mpr ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp he)

/-- Every cost vector has a one-inequality nonuniform LP. The variable is
the excess over its optimum, with a tree represented by its exact excess. -/
theorem menu_exact {T : Type} (cost : Strings N → T → ℝ) (opt : Strings N → ℝ)
    (lo : ∀ x t, opt x ≤ cost x t) :
    ∃ (rep : Strings N → T → ℝ) (offset : Strings N → ℝ),
      (∀ x t, 0 ≤ rep x t ∧ offset x + rep x t = cost x t) ∧
      (∀ x y, 0 ≤ y → opt x ≤ offset x + y) ∧ (∀ x, offset x + 0 = opt x) := by
  refine ⟨fun x t => cost x t - opt x, opt,fun x t => ⟨sub_nonneg.mpr (lo x t),?_⟩,
    fun x _ h => le_add_of_nonneg_right h,fun _ => add_zero _⟩
  exact add_sub_cancel _ _

theorem independent {A : Type} [Fintype A] {R : ℝ}
    (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hm : ∑ a, q a = 1)
    (U : A → Finset (Strings N)) (h : ∀ a, ((U a).card : ℝ) ≤ (2 : ℝ)^R) :
    (∑ a, q a * (U a).card) / (Fintype.card (Strings N) : ℝ) ≤
      (2 : ℝ)^(-(N : ℝ) + R) := by
  rw [add_comm,← sub_eq_add_neg,Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast,strings_card,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ a, q a * (2 : ℝ)^R := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hq a)
    _ = _ := by rw [← sum_mul,hm,one_mul]

end DirectedSteiner.Lower
