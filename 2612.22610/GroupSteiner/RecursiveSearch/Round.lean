import GroupSteiner.RecursiveSearch.Close
import GroupSteiner.RecursiveSearch.Sharing
import GroupSteiner.RecursiveSearch.Exclusion

/-! A synchronous round. All calls at a tick are formed before any
answers are consumed. The batch is a finite set, so it can be evaluated
once per distinct request. Donor choice is immaterial by coherence. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

structure Frame (ι E G : Type*) (t : ℕ) where
  track : ι → Track E G
  prefixSet : ι → Finset G
  word : ι → Word (Mark E) t
  paid : ι → ℕ
  lengths : ι → ℕ
  calls : Finset (Request E G)

namespace Frame
variable {ι E G V : Type*} {P : Params} {h x U t : ℕ} {w : ι → Plan E}
    {D : DAG V E} {F : E → Family G}

def start (w : ι → Plan E) : Frame ι E G 0 :=
  ⟨fun i => Track.init (w i),fun _ => ∅,fun _ => Fin.elim0,
    fun _ => 0,fun _ => 0,∅⟩

variable (s : Frame ι E G t) (P : Params) (U : ℕ)

def label (i : ι) := (s.track i).mark P U

variable [Fintype ι] [LinearOrder ι] [Nonempty ι]

def action := tick s.word (s.label P U)

theorem copies : Copy (Nat.succ_pos t)
    (fun i => appendLetter (s.word i) (s.label P U i)) (s.action P U).words :=
  (tick_trace ..).spec.2.1

theorem last (i : ι) :
    lastLetter (Nat.succ_pos t) ((s.action P U).words i) = s.label P U i := by
  simpa using (s.copies P U).last i

theorem identical {i j : ι} (he : (s.action P U).words i = (s.action P U).words j) :
    s.label P U i = s.label P U j := by rw [← s.last P U i, ← s.last P U j, he]

def donor (i : ι) := ((s.copies P U).old i).choose

theorem donor_word (i : ι) :
    appendLetter (s.word (s.donor P U i)) (s.label P U (s.donor P U i)) =
      (s.action P U).words i := ((s.copies P U).old i).choose_spec

theorem donor_label (i : ι) : s.label P U (s.donor P U i) = s.label P U i := by
  rw [← s.last P U i,← s.donor_word P U i,last_append]

def given (i : ι) := s.prefixSet (s.donor P U i)

def len (i : ι) := codeLen (s.action P U).words i

variable [DecidableEq G] (active : Finset G)

def query (i : ι) := ask active (s.given P U i) (s.len P U i) (s.label P U i)

omit [DecidableEq G] in
theorem given_eq (agree : ∀ i j, s.word i = s.word j → s.prefixSet i = s.prefixSet j)
    {i j : ι} (he : (s.action P U).words i = (s.action P U).words j) :
    s.given P U i = s.given P U j := by
  exact agree _ _ (append_inj.mp ((s.donor_word P U i).trans
    (he.trans (s.donor_word P U j).symm))).1

theorem query_eq (agree : ∀ i j, s.word i = s.word j → s.prefixSet i = s.prefixSet j)
    {i j : ι} (he : (s.action P U).words i = (s.action P U).words j) :
    s.query P U active i = s.query P U active j := by
  have hd : s.len P U i = s.len P U j := codeLen_eq_of_eq he
  rw [query,query,hd,s.given_eq P U agree he,s.identical P U he]

theorem batch_bound (agree : ∀ i j, s.word i = s.word j → s.prefixSet i = s.prefixSet j) :
    weight (batch (s.query P U active)) ≤
      (rows ι).avg (fun i => if (s.label P U i).ask.isSome then 1 else 0) := by
  have hh := batch_weight (s.query P U active) (s.action P U).words
    (fun _ _ => s.query_eq P U active agree) (by
      intro i r he
      obtain ⟨e,_,rfl⟩ := Option.map_eq_some_iff.mp he
      rfl)
  simpa only [query,ask,Option.isSome_map] using hh

variable {P} (O : Oracle P x h F)

def gain (i : ι) := answer O (s.query P U active i)

def advance : Frame ι E G (t+1) where
  track i := (s.track i).step P U (s.given P U i) (s.len P U i) (s.gain U active O i).card
  prefixSet i := s.given P U i ∪ s.gain U active O i
  word := (s.action P U).words
  paid i := s.paid i + (s.action P U).paid i
  lengths i := s.lengths i + s.len P U i
  calls := s.calls ∪ batch (s.query P U active)

def run (w : ι → Plan E) : (t : ℕ) → Frame ι E G t
  | 0 => start w
  | t+1 => (run w t).advance U active O

variable {s U active O}

structure Sound (D : DAG V E) (O : Oracle P x h F) (active : Finset G) (U : ℕ)
    (w : ι → Plan E) (s : Frame ι E G t) : Prop where
  schedule : ∀ i, (s.track i).Scheduled P U (w i) t
  debt : ∀ i, (s.track i).debt ≤ counter P U (s.track i).book
  logged : ∀ i, Logged O active (s.track i).book
  legal : ∀ i, Travel D F P U active (s.track i) (s.prefixSet i)
  agree : ∀ i j, s.word i = s.word j → s.prefixSet i = s.prefixSet j
  waiting : ∀ i j, 0 < (s.track i).age → s.word i = s.word j → s.label P U i = s.label P U j
  reserve : ∀ i, (s.track i).reserve (codeLen s.word i) ≤ s.lengths i
  excluded : Exclusion (P.Q * P.L) U s.word s.prefixSet
    (fun i => blocked (s.track i).book) (fun i => (s.track i).debt) s.paid
  kraft : weight s.calls ≤ (rows ι).avg (fun i => ((s.track i).book.length:ℝ))

omit [LinearOrder ι] in
theorem sound_start (v : ∀ i, Valid P D (w i)) : Sound D O active U w (start w) := by
  refine ⟨fun i => Track.start P U (v i).positive,fun i => le_rfl,?_,
    fun i => Travel.start _ _ _ (v i),fun _ _ _ => rfl,?_,?_,?_,?_⟩
  · intro i b hb
    simp [start,Track.init] at hb
  · intro i j h
    exact (lt_irrefl _ h).elim
  · intro i
    simp [start,Track.init,Track.reserve,fee]
  · simpa only [start,Track.init,blocked_nil] using
      (Exclusion.start (G:=G) (P.Q*P.L) U (start (G:=G) w).word)
  · simp [start,Track.init,weight]

end Frame
end GroupSteiner.Search
