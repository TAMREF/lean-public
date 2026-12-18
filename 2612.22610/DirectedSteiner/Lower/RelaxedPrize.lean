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

private theorem relaxed_factor {k : ℕ} {B ε : ℝ}
    (hb : 0 < B) (he : 0 < ε) (hu : ε ≤ 1) :
    2 + 2 * priceFactor k j * B / (ε * B) ≤ ratio k j / ε := by
  have hp : 0 ≤ priceFactor k j := by unfold priceFactor; positivity
  rw [mul_div_mul_right _ _ hb.ne',le_div_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne',ratio]
  linarith

theorem relaxed_options {k : ℕ} {B ε : ℝ}
    (hj : 0 < j) (hk : G.terminals.card ≤ k)
    (hb : 0 ≤ B) (he : 0 < ε) (hu : ε ≤ 1) (c : Cost V) :
    handles G c k j B ((1+ε)*B) (ratio k j / ε) (relaxedScales B ε) := by
  intro f hf A ha hc
  have hpos (U : Arcs V) : 0 ≤ value G (fun t => f t) U :=
    sum_nonneg (fun t _ => Nat.cast_nonneg _)
  have hr : 1 ≤ ratio k j / ε := by
    have hp : 0 ≤ priceFactor k j := by unfold priceFactor; positivity
    rw [le_div_iff₀ he,ratio]
    linarith
  rcases hb.eq_or_lt with hzero|hb
  · subst B
    obtain ⟨hs,hcost,hdom⟩ := free_optimal G c (p:=fun t => f t) (fun _ _ => Nat.cast_nonneg _)
    exact ⟨free G c,mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)),hs,
      by rw [hcost,mul_zero],(hdom A ha hc).trans (le_mul_of_one_le_left (hpos _) hr)⟩
  let q := ∑ t ∈ hits G A, f t
  have hval : value G (fun t => f t) A = (q : ℝ) := (Nat.cast_sum _ _).symm
  rcases Nat.eq_zero_or_pos q with hzero|hq
  · refine ⟨∅,mem_union_left _ (mem_insert_self _ _),empty_subset _,?_,?_⟩
    · simp only [Cost.bill,sum_empty]
      positivity
    · rw [hval,hzero,Nat.cast_zero]
      exact mul_nonneg (zero_le_one.trans hr) (hpos _)
  have hupper : q ≤ 2*k^2 :=
    (sum_le_sum_of_subset (show hits G A ⊆ G.terminals from filter_subset _ _)).trans hf
  let H := ball G c B G.root
  let C := A ∩ H.arcs
  have hroot : inside G c B G.root := ⟨.root,by rw [Net.self]; exact hb.le⟩
  have hs : hits G A ⊆ hits H C := by
    intro t ht
    obtain ⟨hmem,hr⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hmem,ball_access ha hr hc⟩
  have hcomp : (q : ℝ) ≤ value H (fun t => f t) C := by
    rw [← hval]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨hleg,hbill,hgain⟩ := trial_bound (p:=f) (A:=C) hj hk hb (Nat.cast_pos.mpr hq)
    (mul_pos he hb) hroot inter_subset_right ((c.mono inter_subset_left).trans hc) hcomp
  refine ⟨trial G c f k j G.root B B (ε*B) q,?_,hleg,?_,?_⟩
  · refine mem_union_right _ (mem_biUnion.mpr ⟨G.root,mem_univ _,mem_union_right _ ?_⟩)
    refine mem_biUnion.mpr ⟨(B,B,ε*B),mem_singleton_self _,?_⟩
    exact mem_image.mpr ⟨q,mem_Icc.mpr ⟨hq,hupper⟩,rfl⟩
  · rwa [add_mul,one_mul]
  · rw [hval]
    exact hgain.trans (mul_le_mul_of_nonneg_right (relaxed_factor hb he hu) (hpos _))

end DirectedSteiner.Rounding.Prize
