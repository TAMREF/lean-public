import GroupSteiner.RecursiveSearch.Trail

/-! The copied prefix carries a pointer to its predecessor. The unchanged
suffix uses direct or default solutions and creates no extra queries. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {V E G ι : Type} [DecidableEq G] {P : Params} {x h U t : ℕ} {D : DAG V E}
    {F : E → Family G} {O : Oracle P x h F} {active : Finset G}
    {R : Finset (Request E G)} {l : Trail E G} {I : Finset G} {s : Track E G} {w : Plan E}

def push (l : Trail E G) (q : Option (Request E G)) :=
  q.elim l (fun r => l ++ [Sum.inr r])

theorem follow_step (H : Travel D F P U active s I) (ht : s.Scheduled P U w t)
    (d : ℕ) (hl : Follows D O R D.source (endpoint D s.todo) I l)
    (hr : ∀ r, ask active I d (s.mark P U) = some r → r ∈ R) :
    let q := ask active I d (s.mark P U)
    let a := answer O q
    Follows D O R D.source (endpoint D (s.step P U I d a.card).todo) (I ∪ a) (push l q) := by
  let q := ask active I d (s.mark P U)
  let a := answer O q
  change Follows _ _ _ _ (endpoint D (s.step P U I d a.card).todo) (I ∪ a) (push l q)
  rcases ht.effect I d a.card with ⟨hz,_,he,_⟩|⟨e,p,hz,hf,he,_,_,_⟩
  · have hq : q = none := by simp [q,ask,hz]
    have ha : a = ∅ := by simp [a,hq,answer]
    rw [he,hq,ha,union_empty]
    exact hl
  · let r := send active I d e
    have hq : q = some r := by simp [q,r,ask,hz]
    have ha : a = O.reply r := by rw [show a = answer O q from rfl,hq]; rfl
    have hs := H.suffix
    rw [hf] at hs hl
    have hv : endpoint D p = D.head e := endpoint_eq hs.rest
    rw [he,hv,hq,ha]
    exact hl.join (Follows.use (hr r hq))

namespace Frame
variable [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (U : ℕ) (active : Finset G) (O : Oracle P x h F) (w : ι → Plan E)

def breadcrumbs : (t : ℕ) → ι → Trail E G
  | 0, _ => []
  | t+1, i =>
    let s := run U active O w t
    push (breadcrumbs t (s.donor P U i)) (s.query P U active i)

theorem crumbs_ok (v : ∀ i, Valid P D (w i)) (hu : 0 < U) (t : ℕ) (i : ι) :
    let s := run U active O w t
    Follows D O s.calls D.source (endpoint D (s.track i).todo) (s.prefixSet i)
      (breadcrumbs U active O w t i) := by
  induction t generalizing i with
  | zero =>
    change Follows D O ∅ D.source (endpoint D (w i)) ∅ []
    rw [endpoint_eq (v i).path]
    exact .nil
  | succ t ih =>
    let s := run U active O w t
    let j := s.donor P U i
    have H : Sound D O active U w s := run_sound v hu _
    have hmark : (s.track j).mark P U = (s.track i).mark P U := s.donor_label P U i
    have ht := (H.legal i).copy (H.legal j) hmark
    have hl : Follows D O s.calls D.source (endpoint D (s.track i).todo) (s.prefixSet j)
        (breadcrumbs U active O w t j) := by
      have he : endpoint D (s.track j).todo = endpoint D (s.track i).todo :=
        congrArg (fun z => z.loc D) hmark
      rw [← he]
      exact ih j
    have hb (r) (hr : s.query P U active i = some r) :
        r ∈ (s.advance U active O).calls := mem_union_right _ (mem_batch.mpr ⟨i,hr⟩)
    exact follow_step ht (H.schedule i) (s.len P U i) (hl.weaken subset_union_left) hb


def atBest (s : Frame ι E G t) (f : ι → Trail E G) :=
  if h : ∃ i, s.prefixSet i = prefixBest s then f h.choose else []

omit [Nonempty ι] [LinearOrder ι] in
theorem atBest_ok {s : Frame ι E G t} {f : ι → Trail E G}
    (hf : ∀ i, Follows D O s.calls D.source D.sink (s.prefixSet i) (f i)) :
    Recorded D O ⟨prefixBest s,s.calls⟩ (atBest s f) := by
  intro hn
  have ht : ∃ i, s.prefixSet i = prefixBest s :=
    mem_values.mp ((bestSet_mem (values s.prefixSet)).resolve_left hn.ne_empty)
  rw [atBest,dite_eq_left ht]
  have he := hf ht.choose
  exact ⟨he.path,he.listed,he.group.trans ht.choose_spec⟩

def finishTrail :=
  let s := finalFrame U active O w
  atBest s (fun i => breadcrumbs U active O w (cutoff U active O w) i ++
      ((s.track i).todo.map Prod.fst).map Sum.inl)

theorem round_recorded (v : ∀ i, Valid P D (w i)) (hu : 0 < U) :
    Recorded D O (round U active O w) (finishTrail U active O w) := by
  have H : Sound D O active U w (finalFrame U active O w) := run_sound v hu _
  unfold round finishTrail
  dsimp only
  apply atBest_ok
  intro i
  exact (crumbs_ok U active O w v hu (cutoff U active O w) i).complete (H.legal i).suffix

end Frame
end GroupSteiner.Search
