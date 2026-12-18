import DirectedSteiner.Lower.GroupNetwork

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Groups
open Rounding GroupSteiner

variable {V E K : Type} [Fintype V] [Fintype E] [Fintype K] [DecidableEq K]
  (I : Instance V E K)

set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

private theorem project_path {A : Arcs (V ⊕ K)} (ha : A ⊆ (digraph I).arcs)
    {x : V ⊕ K} (hr : Reach (Sum.inl I.root) A x) :
    Sum.elim (fun v => I.integral.Reach (forget I A) I.root v)
      (fun g => ∃ v, I.integral.Reach (forget I A) I.root v ∧ g ∈ I.groups v) x := by
  induction hr with
  | root => exact Network.Reach.refl ..
  | @step x y _ he ih =>
    have hlink : link I (x,y) := (mem_filter.mp (ha he)).2
    rcases x with u|g
    · rcases y with v|i
      · change (parallel I u v).Nonempty at hlink
        change I.integral.Reach (forget I A) I.root u at ih
        have hm : cheapest I u v hlink ∈ parallel I u v :=
          (exists_min_image (parallel I u v) I.cost hlink).choose_spec.1
        have hf : cheapest I u v hlink ∈ forget I A := by
          refine mem_biUnion.mpr ⟨_,he,?_⟩
          simp [edgeLabel,hlink]
        exact ih.trans ⟨_,.edge hf (mem_filter.mp hm).2⟩
      · exact ⟨u,ih,hlink⟩
    · cases y <;> exact False.elim hlink

omit [Fintype V] [Fintype K] [DecidableEq K] in
private theorem project_value (A : Arcs (V ⊕ K)) :
    (I.value (forget I A) : ℝ) ≤ (prices I).bill A := by
  have hu (S T : Finset E) : (I.value (S ∪ T) : ℝ) ≤ I.value S + I.value T := by
    have he : I.value (S ∪ T) + I.value (S ∩ T) = I.value S + I.value T := sum_union_inter
    have h : 0 ≤ I.value (S ∩ T) := sum_nonneg (fun e _ => I.nonneg e)
    exact_mod_cast (le_add_of_nonneg_right h).trans_eq he
  induction A using Finset.induction_on with
  | empty => simp [forget,Instance.value,Cost.bill]
  | @insert e A he ih =>
    have he' : (I.value (edgeLabel I e).toFinset : ℝ) = (prices I).val e := by
      unfold prices
      cases h : edgeLabel I e <;> simp [Instance.value,h]
    rw [forget,biUnion_insert,Cost.bill,sum_insert he]
    exact (hu _ _).trans (add_le_add he'.le ih)

theorem forget_arcs {A : Arcs (V ⊕ K)} (ha : (digraph I).Feasible A) :
    let S := I.integral.span (forget I A)
    I.feasible S ∧ (I.value S : ℝ) ≤ (prices I).bill A := by
  obtain ⟨ht,hs,_,hr⟩ := I.integral.span_spec (forget I A)
  refine ⟨(I.feasible_iff _).mpr ⟨ht,?_⟩,?_⟩
  · intro i _
    have hi : Sum.inr i ∈ (digraph I).terminals := mem_image_of_mem Sum.inr (mem_univ i)
    obtain ⟨v,hv,hg⟩ := project_path I ha.1 (ha.2 _ hi)
    exact ⟨v,hr v hv,hg⟩
  · have h : I.value (I.integral.span (forget I A)) ≤ I.value (forget I A) :=
      sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => I.nonneg e)
    exact (Rat.cast_le.mpr h).trans (project_value I A)

end DirectedSteiner.Groups
