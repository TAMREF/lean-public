import GroupSteiner.RecursiveSearch.Round

/-! The per-record log stays on the original path. Only the realization
of the prefix moves at an exchange. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search.Frame

variable {ι E G V : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [DecidableEq G] {P : Params} {h x U t : ℕ} {w : ι → Plan E}
    {D : DAG V E} {F : E → Family G} {s : Frame ι E G t}
    {O : Oracle P x h F} {active : Finset G}

theorem Sound.charge (H : Sound D O active U w s) (i : ι) :
    let u := (s.advance U active O).track i
    (blocked u.book = blocked (s.track i).book ∨
      (blocked u.book = blocked (s.track i).book ∪ s.given P U i ∧ (s.track i).debt-1 = 0)) ∧
    u.debt = (s.track i).debt-1 +
      dueTicks P U (s.label P U i) (s.gain U active O i).card ∧
    u.book.length = (s.track i).book.length +
      (if (s.label P U i).ask.isSome then 1 else 0) :=
  (H.schedule i).charge_step O (s.len P U i)

theorem Sound.exclusion_next (H : Sound D O active U w s) (hu : 0 < U) :
    let z := s.advance U active O
    Exclusion (P.Q*P.L) U z.word z.prefixSet
      (fun i => blocked (z.track i).book) (fun i => (z.track i).debt) z.paid := by
  have hh := H.excluded.append H.agree (s.label P U)
  have hc := hh.copy (s.action P U).words (s.donor P U) (s.action P U).paid
    (s.donor_word P U)
    (fun i => congrArg (fun z => z.debt-1) (s.donor_label P U i))
    (tick_trace ..).spec.2.2.1
  have hl := hc.log (fun i => blocked ((s.advance U active O).track i).book)
    (fun i => (H.charge i).1)
  have hg := hl.gain (s.gain U active O)
    (fun i => dueTicks P U (s.label P U i) (s.gain U active O i).card)
    (fun i => pay_answer (s:=s.track i) (I:=s.given P U i) (active:=active)
      O (s.len P U i) hu)
  have hd : (fun i => ((s.advance U active O).track i).debt) =
      (fun i => (s.track i).debt - 1 +
        dueTicks P U (s.label P U i) (s.gain U active O i).card) :=
    funext fun i => (H.charge i).2.1
  dsimp only
  rw [hd]
  exact hg

theorem Sound.kraft_next (H : Sound D O active U w s) :
    weight (s.advance U active O).calls ≤
      (rows ι).avg (fun i => (((s.advance U active O).track i).book.length:ℝ)) := by
  refine (weight_union _ _).trans ?_
  apply (add_le_add H.kraft (s.batch_bound P U active H.agree)).trans
  rw [← Law.add]
  apply Law.mono
  intro i _
  rw [(H.charge i).2.2,Nat.cast_add]
  split <;> simp

theorem Sound.next (H : Sound D O active U w s) (v : ∀ i, Valid P D (w i)) (hu : 0 < U) :
    Sound D O active U w (s.advance U active O) := by
  refine ⟨fun i => (H.schedule i).next (v i).positive _ _ _,
    fun i => (H.schedule i).debt_next (H.debt i) _ _ _,
    fun i => (H.schedule i).log_step O (s.len P U i) (H.logged i),
    ?_,?_,?_,?_,H.exclusion_next hu,H.kraft_next⟩
  · intro i
    have hp := (H.legal i).copy (H.legal (s.donor P U i)) (s.donor_label P U i)
    exact hp.next O (s.len P U i) (H.schedule i) hu
  · intro i j he
    change (s.action P U).words i = (s.action P U).words j at he
    simp only [advance,gain,s.given_eq P U H.agree he,s.query_eq P U active H.agree he]
  · intro i j ha he
    change (s.action P U).words i = (s.action P U).words j at he
    obtain ⟨hb,hc⟩ := (H.schedule i).again (s.given P U i) (s.len P U i)
      (s.gain U active O i).card ha
    have eq := s.identical P U he
    change (s.track i).mark P U = (s.track j).mark P U at eq
    have hd := hb
    have hl := hc
    rw [eq] at hd hl
    simp only [label,advance, Track.next_mark _ _ _ _ hb hc,
      Track.next_mark _ _ _ _ hd hl,eq]
  · intro i
    apply le_trans _ (Nat.add_le_add_right (H.reserve i) (s.len P U i))
    apply (H.schedule i).reserve_step
    intro ha
    apply codeLen_mono
    intro j he
    apply (s.copies P U).together
    exact append_inj.mpr ⟨he,(H.waiting i j ha he.symm).symm⟩

theorem run_sound (v : ∀ i, Valid P D (w i)) (hu : 0 < U) (t : ℕ) :
    Sound D O active U w (run U active O w t) := by
  induction t with
  | zero => exact sound_start v
  | succ t ih => exact ih.next v hu

end GroupSteiner.Search.Frame
