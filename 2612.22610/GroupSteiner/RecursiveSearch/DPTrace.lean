import GroupSteiner.RecursiveSearch.Trail

/-! Backtracking the best prefix. If all rewards are zero, any incoming
arc from a reachable predecessor gives the same empty report. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search.DP
variable {V E G : Type} [Fintype E] [DecidableEq G] {P : Params} {x h : ℕ}
    {F : E → Family G} (D : DAG V E) (O : Oracle P x h F) (active : Finset G)

def Attained (v : V) :=
  ∃ e ∈ incoming D v, advance O active e (table D O active (D.tail e)) = table D O active v

theorem attained (v : V) (h : (incoming D v).Nonempty) : Attained D O active v := by
  let f := fun e => advance O active e (table D O active (D.tail e))
  have he : table D O active v = bestSet ((incoming D v).image f) := table_eq ..
  rcases bestSet_mem ((incoming D v).image f) with hz|hz
  · obtain ⟨e,he'⟩ := h
    have hm := le_bestSet (mem_image_of_mem f he')
    rw [hz,card_empty] at hm
    exact ⟨e,he',(card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)).trans (he.trans hz).symm⟩
  obtain ⟨e,he',hf⟩ := mem_image.mp hz
  exact ⟨e,he',hf.trans he.symm⟩

omit [DecidableEq G] in
theorem predecessor {u v : V} {l : List E} (hp : D.Path u l v) (hu : D.reach u) :
    u = v ∨ (incoming D v).Nonempty := by
  induction hp with
  | nil => exact Or.inl rfl
  | cons e _ ih =>
    obtain ⟨l,hl⟩ := hu
    right
    rcases ih ⟨_,hl.snoc e rfl⟩ with he|hn
    · exact ⟨e,mem_filter.mpr ⟨mem_univ _,he,l,hl⟩⟩
    · exact hn

def trace (v : V) : Trail E G :=
  if h : Attained D O active v then
    let e := h.choose
    trace (D.tail e) ++ [.inr (query active e (table D O active (D.tail e)))]
  else []
termination_by D.rank v
decreasing_by exact rank_lt D h.choose_spec.1

theorem trace_ok (v : V) (hv : D.reach v) :
    Follows D O (largeGraph D O active).calls D.source v (table D O active v)
      (trace D O active v) := by
  induction v using (InvImage.wf D.rank Nat.lt_wfRel.wf).induction with
  | h v ih =>
    rw [trace]
    split
    · rename_i h
      let e := h.choose
      have hm : e ∈ incoming D v := h.choose_spec.1
      have hu := (mem_filter.mp hm).2.2
      have ht := ih _ (rank_lt D hm) hu
      let r := query active e (table D O active (D.tail e))
      have hr : r ∈ (largeGraph D O active).calls := mem_image_of_mem _ (mem_univ e)
      have hj := ht.join (Follows.use hr)
      have he : table D O active (D.tail e) ∪ O.reply r = table D O active v := h.choose_spec.2
      rw [he,show D.head r.edge = v from (mem_filter.mp hm).2.1] at hj
      exact hj
    · rename_i h
      have hn : ¬ (incoming D v).Nonempty := fun he => h (attained D O active v he)
      have he : table D O active v = ∅ := by
        rw [table_eq,not_nonempty_iff_eq_empty.mp hn,image_empty]
        exact (bestSet_mem ∅).resolve_right (notMem_empty _)
      obtain ⟨l,hl⟩ := hv
      have hv' := (predecessor D hl ⟨[],.nil _⟩).resolve_right hn
      rw [he,← hv']
      exact .nil

theorem recorded (bd : D.Bounds P h) :
    Recorded D O (largeGraph D O active) (trace D O active D.sink) :=
  fun _ => trace_ok D O active _ bd.path

end GroupSteiner.Search.DP
