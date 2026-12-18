import GroupSteiner.RecursiveSearch.Local

/-! A certificate for memoization and reconstruction. Replacing all answers
outside the reported request set leaves the entire local output unchanged.
In particular the path can be realized using just the stored child solutions. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {V E G ι : Type*} [DecidableEq G] {P : Params} {x h U t : ℕ}
  {F F' : E → Family G} {O : Oracle P x h F} {O' : Oracle P x h F'}
  {active : Finset G} {D : DAG V E}

def Agree (O : Oracle P x h F) (O' : Oracle P x h F') (R : Finset (Request E G)) :=
  ∀ r ∈ R, O.reply r = O'.reply r

omit [DecidableEq G] in
theorem Agree.restrict {R S : Finset (Request E G)} (a : Agree O O' R) (hs : S ⊆ R) :
    Agree O O' S := fun i hi => a i (hs hi)

section Ticks
open GroupSteiner.Search.Frame
variable [Fintype ι] [Nonempty ι] [LinearOrder ι] {w : ι → Plan E}

theorem advance_agree (s : Frame ι E G t) (a : Agree O O' (s.advance U active O).calls) :
    s.advance U active O = s.advance U active O' := by
  have he : s.gain U active O = s.gain U active O' := by
    funext i
    unfold gain answer
    cases eq : s.query P U active i with
    | none => rfl
    | some r => exact a _ (mem_union_right _ (mem_batch.mpr ⟨i,eq⟩))
  simp only [advance,he]

theorem run_agree (a : Agree O O' (run U active O w t).calls) :
    run U active O w t = run U active O' w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,advance_agree _ a,ih (a.restrict subset_union_left)]

theorem run_sub {j : ℕ} (hj : j ≤ t) :
    (run U active O w j).calls ⊆ (run U active O w t).calls := by
  induction hj with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

theorem cutoff_le_of_hit (hj : t < P.T)
    (hh : Hit P x U (prefixBest (run U active O w t))) : cutoff U active O w ≤ t :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hj,hh⟩))

theorem cutoff_hit (hj : cutoff U active O w < P.T) :
    Hit P x U (prefixBest (finalFrame U active O w)) := by
  have hc : cutoff U active O w ∈ insert P.T (successes U active O w) := min'_mem _ _
  exact (mem_filter.mp ((mem_insert.mp hc).resolve_left hj.ne)).2

theorem final_agree (a : Agree O O' (round U active O w).calls) :
    cutoff U active O w = cutoff U active O' w ∧
    HEq (finalFrame U active O w) (finalFrame U active O' w) := by
  have ha (j) (hj : j ≤ cutoff U active O w) : run U active O w j = run U active O' w j :=
    run_agree (a.restrict (run_sub hj))
  have he : cutoff U active O w = cutoff U active O' w := by
    apply le_antisymm
    · by_contra! ht
      have hb := ht.trans_le (cutoff_le U active O w)
      apply ht.not_ge
      apply cutoff_le_of_hit hb
      rw [ha _ ht.le]
      exact cutoff_hit hb
    · by_contra! ht
      have hb := ht.trans_le (cutoff_le U active O' w)
      apply ht.not_ge
      apply cutoff_le_of_hit hb
      rw [← ha _ le_rfl]
      exact cutoff_hit hb
  refine ⟨he,?_⟩
  unfold finalFrame
  rw [ha _ le_rfl]
  exact he ▸ HEq.rfl

theorem final_data (a : Agree O O' (round U active O w).calls) :
    round U active O w = round U active O' w ∧
    (finalFrame U active O w).track = (finalFrame U active O' w).track := by
  have aux {j k : ℕ} {s : Frame ι E G j} {s' : Frame ι E G k}
      (e : j = k) (he : HEq s s') :
      (Output.mk (prefixBest s) s.calls = Output.mk (prefixBest s') s'.calls) ∧
        s.track = s'.track := by
    subst k
    rw [eq_of_heq he]
    exact ⟨rfl,rfl⟩
  exact aux (final_agree a).1 (final_agree a).2

end Ticks

theorem screen_agree {S : Finset (Plan E)} (a : Agree O O' (screen O active U S).out.calls) :
    screen O active U S = screen O' active U S := by
  by_cases hn : S.Nonempty
  · let : Nonempty S := hn.to_subtype
    let := rowOrder S
    have ha : Agree O O' (round U active O (Subtype.val : S → Plan E)).calls := by
      rw [screen,dite_eq_left hn] at a
      exact a
    simp only [screen,dite_eq_left hn,(final_data ha).1,(final_data ha).2]
  · simp only [screen,dite_eq_right hn]

theorem eliminate_agree {S : Finset (Plan E)} {n : ℕ}
    (a : Agree O O' (eliminate O active U n S).calls) :
    eliminate O active U n S = eliminate O' active U n S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [eliminate] at a
    rw [eliminate,eliminate]
    by_cases hn : S.Nonempty
    · simp only [ite_eq_left hn] at *
      have hq : Agree O O' (screen O active U S).out.calls := by
        split at a
        · exact a
        · exact a.restrict subset_union_left
      rw [← screen_agree hq]
      split
      · rfl
      · rename_i hm
        rw [ite_eq_right hm] at a
        rw [ih (a.restrict subset_union_right)]
    · rw [ite_eq_right hn,ite_eq_right hn]

variable [Fintype E]

theorem small_agree (a : Agree O O' (smallGraph D O active).calls) :
    smallGraph D O active = smallGraph D O' active := by
  have ha (u) (hu : u ∈ guesses P active.card) :
      attempt D O active u = attempt D O' active u :=
    eliminate_agree (a.restrict (fun _ hr => mem_biUnion.mpr ⟨u,hu,hr⟩))
  unfold smallGraph
  dsimp only
  apply congrArg₂ Output.mk
  · apply congrArg bestSet
    apply image_congr
    intro u hu
    exact congrArg Output.groups (ha u hu)
  · ext r
    simp only [mem_biUnion]
    apply exists_congr
    intro u
    exact and_congr_right fun hu => by rw [ha u hu]

theorem large_agree (a : Agree O O' (largeGraph D O active).calls) :
    largeGraph D O active = largeGraph D O' active := by
  have ht (v) : DP.table D O active v = DP.table D O' active v := by
    induction v using (InvImage.wf D.rank Nat.lt_wfRel.wf).induction with
    | h v ih =>
      rw [DP.table_eq,DP.table_eq]
      apply congrArg bestSet
      apply image_congr
      intro e he
      dsimp only
      rw [← ih _ (DP.rank_lt D he)]
      unfold DP.advance
      rw [a _ (mem_image.mpr ⟨e,mem_univ _,rfl⟩)]
  simp only [largeGraph,ht]

theorem replay (a : Agree O O' (localSolve D O active).calls) :
    localSolve D O active = localSolve D O' active := by
  unfold localSolve at *
  by_cases hh : h < P.q
  · simp only [ite_eq_left hh] at a ⊢
    exact small_agree a
  · simp only [ite_eq_right hh] at a ⊢
    exact large_agree a

end GroupSteiner.Search
