import DirectedSteiner.Lower.SlackCore
import DirectedSteiner.Lower.SlackDyadic
import DirectedSteiner.Lower.PrizeSearch
import DirectedSteiner.Lower.TrialBound

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768


theorem exact_options {k B : ℕ}
    (hj : 0 < j) (hk : G.terminals.card ≤ k)
    (hi : ∀ e ∈ G.arcs, ∃ n : ℕ, c.val e = n) :
    handles G c k j B B (((Nat.log 2 B : ℝ)+2) * ratio k j) (exactScales B) := by
  intro f hf A ha hc
  let p := fun t => (f t : ℝ)
  have hp (t : V) (_ : t ∈ G.terminals) : 0 ≤ p t := Nat.cast_nonneg _
  have hval (Y : Arcs V) : 0 ≤ value G p Y := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hratio : 1 ≤ ratio k j := by
    have hprice : 0 ≤ priceFactor k j := by unfold priceFactor; positivity
    unfold ratio
    linarith only [hprice]
  have hlog : 0 ≤ (Nat.log 2 B : ℝ) + 2 := by positivity
  by_cases hx : 0 < value G p A
  · obtain ⟨S,hs,hne,hgain,d,hd,hl,hu⟩ := slack_group ha hc hi hp hx
    have hterm : S ⊆ G.terminals := hs.trans (filter_subset _ _)
    obtain ⟨v,hv,U,hU,hbill,hcover⟩ := slack_core ha hc hne hs hl hu
    suffices ∃ Y ∈ options G c f k j (exactScales B),
        Y ⊆ G.arcs ∧ c.bill Y ≤ B ∧ gain p S ≤ ratio k j * value G p Y by
      obtain ⟨Y,hy,hsub,hyc,hyp⟩ := this
      refine ⟨Y,hy,hsub,hyc,?_⟩
      rw [mul_assoc]
      exact hgain.trans (mul_le_mul_of_nonneg_left hyp hlog)
    rcases hd with rfl|⟨i,hi',he⟩
    · simp only [Nat.cast_zero,sub_zero,mul_zero] at hv hbill
      let Y := G.route c G.root v ∪ free G c
      obtain ⟨hpath,hr,_⟩ := G.route_spec c G.root v hv.1
      obtain ⟨hfsub,hfree,_⟩ := free_optimal G c hp
      have huf : U ⊆ free G c := by
        intro e he
        have hcost : c.val e ≤ c.bill U := single_le_sum (fun e _ => c.pos e) he
        exact mem_filter.mpr ⟨(mem_filter.mp (hU he)).1,
          le_antisymm (hcost.trans hbill) (c.pos e)⟩
      have hsy : S ⊆ hits G Y := by
        intro t ht
        exact mem_filter.mpr ⟨hterm ht,concatenate hr (hcover t ht)
          subset_union_left (huf.trans subset_union_right)⟩
      refine ⟨Y,?_,union_subset hpath hfsub,?_,?_⟩
      · exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,
          mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))⟩)
      · exact (c.union _ _).trans (by rw [hfree,add_zero]; exact hv.2)
      · apply le_trans _ (le_mul_of_one_le_left (hval Y) hratio)
        exact sum_le_sum_of_subset_of_nonneg hsy (fun _ _ _ => Nat.cast_nonneg _)
    · let q := ∑ t ∈ S, f t
      have hq : (q : ℝ) = gain p S := by rw [gain]; exact Nat.cast_sum _ _
      have hpos : 0 < (q : ℝ) := hq.symm ▸ pos_of_mul_pos_right (hx.trans_le hgain) hlog
      have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
      have hq2 : q ≤ 2*k^2 := (sum_le_sum_of_subset_of_nonneg hterm
        (fun _ _ _ => Nat.zero_le _)).trans hf
      have hd' : 0 < (d : ℝ) := by rw [he]; positivity
      have hsy : S ⊆ hits (ball G c (B-d) v) U := by
        intro t ht
        exact mem_filter.mpr ⟨hterm ht,hcover t ht⟩
      have hprize : (q : ℝ) ≤ value (ball G c (B-d) v) p U :=
        hq.trans_le (sum_le_sum_of_subset_of_nonneg hsy (fun _ _ _ => Nat.cast_nonneg _))
      let Y := trial G c f k j v (B-d) (4*d) d q
      obtain ⟨hy,hcost,hresult⟩ := trial_bound (p:=f) hj hk (by positivity : 0 < 4*(d:ℝ))
        hpos hd' hv hU hbill hprize
      have hscale : ((B:ℝ)-d,4*(d:ℝ),(d:ℝ)) ∈ exactScales B := by
        refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
        simp [he]
      refine ⟨Y,?_,hy,?_,?_⟩
      · exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,
          mem_union_right _ (mem_biUnion.mpr ⟨_,hscale,
          mem_image.mpr ⟨q,mem_Icc.mpr ⟨hq1,hq2⟩,rfl⟩⟩)⟩)
      · exact hcost.trans_eq (sub_add_cancel _ _)
      · have hfactor : 2 + 2 * priceFactor k j * (4*(d:ℝ)) / d = ratio k j := by
          unfold ratio
          field_simp
          ring
        rw [hfactor] at hresult
        exact hq.symm.trans_le hresult
  · refine ⟨∅,mem_union_left _ (mem_insert_self ..),empty_subset _,?_,?_⟩
    · simp [Cost.bill]
    · exact (le_of_not_gt hx).trans (mul_nonneg
        (mul_nonneg hlog (zero_le_one.trans hratio)) (hval _))

end DirectedSteiner.Rounding.Prize
