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

private theorem orient_tree {S : Finset E} {U : Finset V} (h : I.integral.Tree S U) :
    ∃ A ⊆ (digraph I).arcs, (∀ v ∈ U, Reach (digraph I).root A (.inl v)) ∧
      (prices I).bill A ≤ (I.value S : ℝ) := by
  let : DecidableEq (V ⊕ K) := Classical.typeDecidableEq _
  induction h with
  | root =>
    refine ⟨∅,empty_subset _,?_,by simp [Cost.bill,Instance.value]⟩
    intro v hv
    rw [mem_singleton.mp hv]
    exact .root
  | @grow S U e u v _ hu _ hj he ih =>
    obtain ⟨A,ha,hr,hcost⟩ := ih
    let a : (V ⊕ K) × (V ⊕ K) := (.inl u,.inl v)
    have hm : e ∈ parallel I u v := mem_filter.mpr ⟨mem_univ _,hj⟩
    have hn : (parallel I u v).Nonempty := ⟨e,hm⟩
    have hleg : a ∈ (digraph I).arcs := mem_filter.mpr ⟨mem_univ _,hn⟩
    have hprice : (prices I).val a ≤ (I.cost e : ℝ) := by
      have hc : I.cost (cheapest I u v hn) ≤ I.cost e :=
        (exists_min_image (parallel I u v) I.cost hn).choose_spec.2 e hm
      simpa [a,prices,edgeLabel,hn] using hc
    refine ⟨insert a A,insert_subset hleg ha,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact .step ((hr _ hu).mono (subset_insert _ _)) (mem_insert_self a _)
      · exact (hr _ hw).mono (subset_insert _ _)
    · apply ((prices I).insert_le a A).trans
      rw [Instance.value,sum_insert he,Rat.cast_add]
      exact add_le_add hprice hcost

theorem orient {S : Finset E} (h : I.feasible S) :
    ∃ A, (digraph I).Tree A ∧ (prices I).bill A ≤ (I.value S : ℝ) := by
  have terminal (t : V ⊕ K) (ht : t ∈ (digraph I).terminals) : ∃ g, Sum.inr g = t := by
    obtain ⟨g,_,he⟩ := mem_image.mp ht
    exact ⟨g,he⟩
  let : DecidableEq (V ⊕ K) := Classical.typeDecidableEq _
  obtain ⟨U,ht,hcover⟩ := h
  obtain ⟨A,ha,hr,hcost⟩ := orient_tree I ht
  let F := (digraph I).arcs.filter fun a => edgeLabel I a = none
  have hf : (prices I).bill F = 0 := by
    apply sum_eq_zero
    intro a hm
    have he : edgeLabel I a = none := (mem_filter.mp hm).2
    simp [prices,he]
  have hfeas : (digraph I).Feasible (A ∪ F) := by
    refine ⟨union_subset ha (filter_subset _ _),?_⟩
    intro t ht
    obtain ⟨g,rfl⟩ := terminal t ht
    obtain ⟨v,hv,hg⟩ := hcover g
    have he : (Sum.inl v,Sum.inr g) ∈ F :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
    exact .step ((hr _ hv).mono subset_union_left) (mem_union_right _ he)
  refine ⟨(digraph I).prune (A ∪ F),(digraph I).pruned _ hfeas,?_⟩
  apply ((digraph I).prune_cost _ _).trans
  exact ((prices I).union A F).trans (by rw [hf,add_zero]; exact hcost)

end DirectedSteiner.Groups
