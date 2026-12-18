import GroupSteiner.EntropyExchange.Entropy

/-! Discrete integration of the stopping-condition bound. Sorting by removal
of a maximum gives the same constant as the continuous tail integral; no
measure-theoretic assumptions on the sample are necessary. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

variable {ι : Type*}

theorem log_increment {n : ℝ} (hn : 0 ≤ n) :
    n * (lg (n+1) - lg n) ≤ lg (Real.exp 1) := by
  rcases hn.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact lg_e_pos.le
  have ht := gibbs h.le (by linarith : 0 < n+1)
  rw [lg_div h.ne' (by linarith)] at ht
  linarith

theorem finite_layer_bound (s : Finset ι) (r : ι → ℝ) {C : ℝ} (hc : 0 < C)
    (hr : ∀ i ∈ s, 0 < r i)
    (ht : ∀ i ∈ s, ((s.filter (fun j => r j ≤ r i)).card:ℝ) ≤ C * r i) :
    ∑ i ∈ s, lg (1 / r i) ≤ s.card * (lg C - lg s.card + lg (Real.exp 1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,him⟩ := exists_max_image s r h
    have htot := ht i hi
    rw [filter_eq_self.mpr him] at htot
    have hsize : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr h
    have hmax : lg (1 / r i) ≤ lg C - lg s.card := by
      rw [← lg_div hc.ne' hsize.ne']
      apply lg_mono (one_div_pos.mpr (hr i hi))
      rw [div_le_div_iff₀ (hr i hi) hsize,one_mul]
      exact htot
    have hr' : ∀ j ∈ s.erase i, 0 < r j := fun j hj => hr j (mem_of_mem_erase hj)
    have ht' : ∀ j ∈ s.erase i,
        (((s.erase i).filter (fun k => r k ≤ r j)).card:ℝ) ≤ C * r j := by
      intro j hj
      refine le_trans ?_ (ht j (mem_of_mem_erase hj))
      exact_mod_cast card_le_card (filter_subset_filter _ (erase_subset i s))
    have hy := ih (s.erase i) (erase_ssubset hi) hr' ht'
    have he : (s.card:ℝ) = (s.erase i).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [← add_sum_erase s _ hi, he]
    rw [he] at hmax
    linarith [log_increment (n:=((s.erase i).card:ℝ)) (by positivity)]

theorem finite_tail_mean (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i)
    (ht : ∀ i ∈ s, ((s.filter (fun j => r j ≤ r i)).card:ℝ) ≤ 256 * s.card * r i) :
    ∑ i ∈ s, lg (1 / r i) ≤ s.card * (8 + lg (Real.exp 1)) := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have hs : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr h
  have hn : lg 256 = 8 := by have h := lg_pow_two 8; norm_num at h; exact h
  have hu := finite_layer_bound s r (C:=256*s.card) (by positivity) hr ht
  rw [lg_mul (by norm_num) hs.ne',hn,add_sub_cancel_right] at hu
  exact hu

/-- Exact real threshold, with the strict inequality from Section 7. -/
theorem finite_tail_prob (s : Finset ι) (r : ι → ℝ) (hs : s.Nonempty)
    (hr : ∀ i ∈ s, 0 < r i)
    (ht : ∀ i ∈ s, ((s.filter (fun j => r j ≤ r i)).card:ℝ) ≤ 256 * s.card * r i)
    (v : ℝ) :
    ((s.filter (fun i => v < lg (1 / r i))).card:ℝ) / s.card ≤
      min 1 (256 * (2:ℝ)^(-v)) := by
  have hsr : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  let a := s.filter (fun i => v < lg (1 / r i))
  apply le_min
  · rw [div_le_iff₀ hsr,one_mul]
    exact_mod_cast card_filter_le _ _
  rw [div_le_iff₀ hsr]
  change (a.card:ℝ) ≤ _
  rcases a.eq_empty_or_nonempty with h|h
  · simp only [h, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨i,hi,hmax⟩ := exists_max_image a r h
  obtain ⟨his,hv⟩ := mem_filter.mp hi
  have hsub : a ⊆ s.filter (fun j => r j ≤ r i) := fun j hj =>
    mem_filter.mpr ⟨(mem_filter.mp hj).1, hmax j hj⟩
  have hpow := (Real.lt_logb_iff_rpow_lt two_gt_one (one_div_pos.mpr (hr i his))).mp hv
  have hi' : r i < (2:ℝ)^(-v) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div]
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2^v), mul_comm]
    exact (lt_div_iff₀ (hr i his)).mp hpow
  refine le_trans (by exact_mod_cast card_le_card hsub :
    (a.card:ℝ) ≤ ((s.filter (fun j => r j ≤ r i)).card:ℝ)) ((ht i his).trans ?_)
  rw [mul_right_comm (256:ℝ) ((s.card):ℝ)]
  gcongr

end GroupSteiner
