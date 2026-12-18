import DirectedSteiner.Fixed.Tower

/-! A minimal separating set of coordinates gives a bijection.
Deleting one coordinate produces a witness that synthesizes its unit vector. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Code

variable {K : Type} [Field K] {D w m : ℕ} (A : Code K D w m)

def separates (s : Finset (Fin m)) : Prop :=
  ∀ x, (∀ j ∈ s, A.E x j = 0) → x = 0

theorem encoded (x : Vec K w) : A.E x ∈ A.family (D+1) :=
  A.nested (show 1 ≤ D+1 by omega) (A.single x)

theorem distance {x y : Vec K m} (hx : x ∈ A.family (D+1)) (hy : y ∈ A.family (D+1))
    (he : x ≠ y) : 3*m ≤ 4*(univ.filter (fun i => x i ≠ y i)).card := by
  have hv := A.vanish ((A.family (D+1)).sub_mem hx hy) (sub_ne_zero.mpr he)
  simp only [zeros,Pi.sub_apply,sub_eq_zero] at hv
  have hc := card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
  rw [card_univ,Fintype.card_fin] at hc
  change 3*m ≤ 4*(univ.filter (fun i => ¬ x i = y i)).card
  omega

theorem separates_support {x : Vec K w} (hx : x ≠ 0) :
    A.separates (univ.filter fun j => A.E x j ≠ 0) := by
  have hm : 0 < m := A.positive.trans_le A.length
  have hv := A.vanish (A.encoded x) (fun e => hx (A.inj (e.trans (map_zero A.E).symm)))
  intro y hy
  by_contra hn
  have hu := A.vanish (A.encoded y) (fun e => hn (A.inj (e.trans (map_zero A.E).symm)))
  have hc : (univ : Finset (Fin m)) ⊆ zeros (A.E x) ∪ zeros (A.E y) := by
    intro j hj
    by_cases h : A.E x j = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hy j (mem_filter.mpr ⟨hj,h⟩)⟩)
  have hh := (card_le_card hc).trans (card_union_le ..)
  rw [card_univ,Fintype.card_fin] at hh
  omega

def readAt (s : Finset (Fin m)) (x : Vec K w) : s → K := fun j => A.E x j

theorem information {J : Finset (Fin m)} (hJ : A.separates J) :
    ∃ s ⊆ J, Function.Bijective (A.readAt s) := by
  let C := J.powerset.filter A.separates
  obtain ⟨s,hs,hmin⟩ := exists_min_image C card
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hJ⟩⟩
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hs
  rw [mem_powerset] at hsub
  have pivot (i : s) : ∃ v, A.E v i ≠ 0 ∧ ∀ j : s, j ≠ i → A.E v j = 0 := by
    have hf : ¬ A.separates (s.erase i) := by
      intro h
      have hc := hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset ..).trans hsub),h⟩)
      exact (card_erase_lt_of_mem i.property).not_ge hc
    unfold separates at hf
    push Not at hf
    obtain ⟨v,hv,hne⟩ := hf
    refine ⟨v,fun h => hne (hsep v ?_),fun j hj =>
      hv _ (mem_erase.mpr ⟨fun he => hj (Subtype.ext he),j.property⟩)⟩
    intro j hj
    by_cases he : j = i.val
    · exact he.symm ▸ h
    exact hv _ (mem_erase.mpr ⟨he,hj⟩)
  choose v hv hz using pivot
  refine ⟨s,hsub,?_,?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply hsep
    intro j hj
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun h ⟨j,hj⟩
  · intro y
    refine ⟨∑ i : s, (y i / A.E (v i) i) • v i,?_⟩
    funext j
    rw [readAt,map_sum]
    simp only [Finset.sum_apply]
    rw [sum_eq_single j]
    · rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (hv _)]
    · intro i _ hij
      rw [map_smul,Pi.smul_apply,hz i j (Ne.symm hij),smul_zero]
    · exact fun h => (h (mem_univ _)).elim

theorem independent [Fintype K] {x : Vec K w} (hx : x ≠ 0) :
    ∃ s : Finset (Fin m), s.card = w ∧ (∀ i : s, A.E x i ≠ 0) ∧
      Function.Bijective (A.readAt s) := by
  obtain ⟨s,hs,hb⟩ := A.information (A.separates_support hx)
  have he := Fintype.card_congr (Equiv.ofBijective _ hb)
  simp only [Vec,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at he
  exact ⟨s,(Nat.pow_right_injective Fintype.one_lt_card he).symm,
    fun i => (mem_filter.mp (hs i.property)).2,hb⟩

end DirectedSteiner.Fixed.Code
