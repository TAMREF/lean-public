import DirectedSteiner.Lower.PrizeSimplex

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {V : Type} [Fintype V] (M : Market V) (p : V → ℝ)

private theorem root_amount (y : Arm V → ℝ) (t : V) :
    M.mass (shares p y) [] t = if 1 ≤ p t then
      (∑ o ∈ M.leaves t, y ⟨t,o⟩) / p t else 0 := by
  by_cases ht : 1 ≤ p t <;> simp [Market.mass,ancestor,shares,ht,sum_div]

private theorem shares_pos {y : Arm V → ℝ} (hy : simplex M p y) (w : List V) (t : V) :
    0 ≤ M.mass (shares p y) w t := by
  apply sum_nonneg
  intro o ho
  unfold shares
  split
  · split
    · rename_i ht
      exact div_nonneg (hy.1 _ (mem_sigma.mpr
        ⟨mem_filter.mpr ⟨(M.mem.mp ho).2.1,ht⟩,ho⟩)) (zero_le_one.trans ht)
    · exact le_rfl
  exact le_rfl

private theorem cap_preserved (y : Arm V → ℝ) {i : ℕ} {w : List V}
    (hw : w ∈ words V (i+1)) :
    (partialAlloc M p y).cap w = (M.allocation (shares p y)).cap w := by
  have hn : w ≠ [] := by
    have he := in_words.mp hw
    rintro rfl
    simp at he
  exact ite_eq_right hn

theorem simplex_rules (hm : M.Limits) (hq : M.q = 1)
    {y : Arm V → ℝ} (hy : simplex M p y) :
    PartialRules (partialAlloc M p y) M.G M.j ∧
    (partialAlloc M p y).Live M.G M.j ∧ normalized (partialAlloc M p y) M.G p ∧
    (partialAlloc M p y).phi M.G M.c M.j 1 = objective M p y := by
  let z := shares p y
  have hsum : ∑ t ∈ M.G.terminals.filter (fun t => 1 ≤ p t),
      ∑ o ∈ M.leaves t, y ⟨t,o⟩ = 1 := by
    simpa only [arms,sum_sigma] using hy.2
  have hpos (t : V) (ht : t ∈ M.G.terminals.filter (fun t => 1 ≤ p t)) :
      0 ≤ ∑ o ∈ M.leaves t, y ⟨t,o⟩ :=
    sum_nonneg fun o ho => hy.1 _ (mem_sigma.mpr ⟨ht,ho⟩)
  have hone (t : V) : M.mass z [] t ≤ 1 := by
    by_cases ht : t ∈ M.G.terminals
    · rw [root_amount M p y]
      split
      · rename_i hp
        apply (div_le_one (zero_lt_one.trans_le hp)).mpr
        exact ((single_le_sum hpos (mem_filter.mpr ⟨ht,hp⟩)).trans_eq hsum).trans hp
      exact zero_le_one
    rw [M.absent z [] t ht]
    exact zero_le_one
  have hmax (w : List V) (t : V) : M.mass z w t ≤ (partialAlloc M p y).cap w := by
    by_cases hw : w = []
    · subst w
      simpa [partialAlloc] using hone t
    exact (M.max_mass z w t).trans_eq (ite_eq_right hw).symm
  have hn := shares_pos M p hy
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · simp [partialAlloc]
    · intro w _
      exact ⟨(hn w M.G.root).trans (hmax w M.G.root),fun t => ⟨hn w t,hmax w t⟩⟩
    · intro w hw v
      let t := M.winner z (v::w)
      have he : (partialAlloc M p y).cap (v::w) = M.mass z (v::w) t :=
        by simp [partialAlloc,Market.allocation,z,t]
      rw [he]
      apply le_trans _ (hmax w t)
      rw [M.recurse z w hw t]
      exact single_le_sum (fun u _ => hn (u::w) t) (mem_univ v)
    · intro w hw
      funext t
      simp only [Finset.sum_apply]
      exact M.recurse z w hw t
    · intro w hw t
      have hne : w ≠ [] := by
        rintro rfl
        have := hm.depth
        simp at hw
        omega
      split
      · rename_i ht
        apply le_antisymm (hmax w t)
        have he : (partialAlloc M p y).cap w = M.mass z w (M.winner z w) :=
          ite_eq_right hne
        rw [he]
        by_cases ht' : M.winner z w = t
        · rw [ht']
        exact (M.leaf_zero z hw (fun hx => ht' (hx.trans ht.symm))).trans_le (hn w t)
      · rename_i ht
        exact M.leaf_zero z hw ht
    · exact fun w _ t ht => M.absent z w t ht
  · intro i hi w hw hcap
    rw [cap_preserved M p y hw] at hcap
    exact M.live z i hi w hw hcap
  · unfold normalized
    apply Eq.trans _ hsum
    rw [sum_filter]
    apply sum_congr rfl
    intro t _
    change p t * M.mass (shares p y) [] t = _
    rw [root_amount M p y]
    split
    · rename_i ht
      exact mul_div_cancel₀ _ (zero_lt_one.trans_le ht).ne'
    exact mul_zero _
  · rw [objective,Market.value,hq,Allocation.phi,Allocation.phi]
    apply sum_congr rfl
    intro i _
    apply congrArg (fun x => Allocation.price M.j 1 i * x)
    rw [Allocation.layer,Allocation.layer]
    apply sum_congr rfl
    intro w hw
    rw [cap_preserved M p y hw]

end DirectedSteiner.Rounding.Prize
