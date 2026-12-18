import DirectedSteiner.Fixed.CellBound
import DirectedSteiner.Ragavan.Proofs.thm_stages

/-! The binary difference identity, with no design hypothesis. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Binary.Design

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem stage_identity (j : ℕ) :
    let I := Fin (widthAt j)
    ∃ (U T : Type) (fu : Fintype U) (ft : Fintype T)
      (s : U → Finset I) (r : T → Finset I) (f : T → (U → Bit) → Bit),
      letI : Fintype U := fu
      letI : Fintype T := ft
      Function.Injective s ∧ Function.Injective r ∧
      (∀ u, (s u).card ≤ 1+64*j) ∧ (∀ t, (r t).card ≤ capAt j) ∧
      ∀ (y : U → Bit) (l : I → Bit),
       (∑ t, (∏ i ∈ r t, l i) * (f t y + f t (y + fun u => ∏ i ∈ s u, l i))) =
       ∏ i, l i := by
  let I := Fin (widthAt j)
  obtain ⟨⟨F, hd, hq, ha, _⟩, _⟩ := DesignPIR.thm_stages j
  let ext (y : ↥F.querySets → Bit) (u : Finset I) :=
    if h : u ∈ F.querySets then y ⟨u,h⟩ else 0
  let piece (a : Finset I) (y : ↥F.querySets → Bit) :=
    ∑ m ∈ F.terms with m.1 = a, ∏ u ∈ m.2, ext y u
  refine ⟨↥F.querySets, ↥F.answerSets, inferInstance, inferInstance,
    Subtype.val, Subtype.val, fun t => piece t.val, Subtype.val_injective,
    Subtype.val_injective, fun u => hq _ u.property, fun t => ha _ t.property, ?_⟩
  intro y l
  have hmaps : ∀ m ∈ F.terms, m.1 ∈ F.answerSets :=
    fun m hm => mem_image_of_mem Prod.fst hm
  have expansion (z : Finset I → Bit) :
      (∑ t : ↥F.answerSets, (∏ i ∈ t.val, l i) * piece t.val (fun u => z u.val)) = F l z := by
    refine (sum_attach F.answerSets (fun a => (∏ i ∈ a, l i) *
      piece a (fun u => z u.val))).trans ?_
    refine Eq.trans ?_ (congrFun (congrFun
      (DesignPIR.Lib.BooleanCube.eq_sum_terms F) l) z).symm
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := Prod.fst) hmaps
      (fun m => DesignPIR.monomial m.1 m.2 l z))
    refine sum_congr rfl fun a _ => ?_
    dsimp only [piece]
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hmem, rfl⟩ := mem_filter.mp hm
    unfold DesignPIR.monomial
    congr 1
    refine prod_congr rfl fun u hu => ?_
    have h : u ∈ F.querySets := mem_biUnion.mpr ⟨m, hmem, hu⟩
    exact dite_eq_left h
  have hplain : (fun u : ↥F.querySets => ext y u.val) = y := by
    funext u
    exact dite_eq_left u.property
  have hshift : (fun u : ↥F.querySets => (ext y + DesignPIR.shift l) u.val) =
      y + fun u => ∏ i ∈ u.val, l i := by
    funext u
    exact congrArg (· + DesignPIR.shift l u.val) (congrFun hplain u)
  have h₀ := expansion (ext y)
  have h₁ := expansion (ext y + DesignPIR.shift l)
  rw [hplain] at h₀
  rw [hshift] at h₁
  simp only [mul_add, sum_add_distrib]
  exact (congrArg₂ (· + ·) h₀ h₁).trans
    ((add_comm _ _).trans (congrFun (congrFun hd l) (ext y)))

end DirectedSteiner.Fixed.Binary.Design
