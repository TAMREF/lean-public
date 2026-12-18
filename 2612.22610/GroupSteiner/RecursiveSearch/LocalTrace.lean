import GroupSteiner.RecursiveSearch.DPTrace
import GroupSteiner.RecursiveSearch.FrameTrace

/-! Retrieving the trail of the successful attempt. These functions read
the same finite tables as search. Ties only choose between equal reports. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {V E G : Type} [DecidableEq G] {P : Params} {x h U : ℕ} {D : DAG V E}
    {F : E → Family G} (O : Oracle P x h F) (active : Finset G)

def screenTrail (U : ℕ) (S : Finset (Plan E)) : Trail E G :=
  if hn : S.Nonempty then
    letI : Nonempty S := hn.to_subtype
    letI := rowOrder S
    Frame.finishTrail U active O (Subtype.val : S → Plan E)
  else []

theorem screen_recorded {S : Finset (Plan E)} (v : ∀ w ∈ S, Valid P D w) (hu : 0 < U) :
    Recorded D O (screen O active U S).out (screenTrail O active U S) := by
  by_cases hn : S.Nonempty
  · let : Nonempty S := hn.to_subtype
    let := rowOrder S
    rw [screen,screenTrail,dite_eq_left hn,dite_eq_left hn]
    exact Frame.round_recorded U active O (Subtype.val : S → Plan E) (fun i => v _ i.2) hu
  · rw [screen,dite_eq_right hn]
    exact fun he => (not_nonempty_empty he).elim

def elimTrail (U : ℕ) : ℕ → Finset (Plan E) → Trail E G
  | 0, _ => []
  | n+1, S =>
    if S.Nonempty then
      if Hit P x U (screen O active U S).out.groups then screenTrail O active U S
      else elimTrail U n (screen O active U S).keep
    else []

variable [Fintype E]

theorem elim_recorded (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) (hu : 0 < U)
    {S : Finset (Plan E)} (v : ∀ w ∈ S, Valid P D w) (n : ℕ) :
    Recorded D O (eliminate O active U n S) (elimTrail O active U n S) := by
  induction n generalizing S with
  | zero => exact fun he => (not_nonempty_empty he).elim
  | succ n ih =>
    rw [eliminate,elimTrail]
    dsimp only
    by_cases hn : S.Nonempty
    · rw [ite_eq_left hn,ite_eq_left hn]
      by_cases ht : Hit P x U (screen O active U S).out.groups
      · rw [ite_eq_left ht,ite_eq_left ht]; exact screen_recorded O active v hu
      · rw [ite_eq_right ht,ite_eq_right ht]
        have hsub := (screen_spec O active bd hx hu v).2.2.1
        exact fun he => (ih (fun _ hw => v _ (hsub hw)) he).weaken subset_union_right
    · rw [ite_eq_right hn]
      exact fun he => (not_nonempty_empty he).elim

variable (D : DAG V E)

def smallTrail :=
  if h : ∃ u ∈ guesses P active.card,
      (attempt D O active u).groups = (smallGraph D O active).groups then
    elimTrail O active h.choose (passes P) (records P D)
  else []

theorem small_recorded (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) :
    Recorded D O (smallGraph D O active) (smallTrail O active D) := by
  intro hn
  have ht : ∃ u ∈ guesses P active.card,
      (attempt D O active u).groups = (smallGraph D O active).groups :=
    mem_image.mp ((bestSet_mem _).resolve_left hn.ne_empty)
  rw [smallTrail,dite_eq_left ht]
  have he := ht.choose_spec.2
  have hb : (attempt D O active ht.choose).groups.Nonempty := he.symm ▸ hn
  have hc := elim_recorded O active bd hx (guess_bounds ht.choose_spec.1).1
    (fun _ hw => records_valid (P:=P) (D:=D) hw) (passes P) hb
  refine ⟨hc.path,?_,hc.group.trans he⟩
  exact fun r hr => mem_biUnion.mpr ⟨ht.choose,ht.choose_spec.1,hc.listed r hr⟩

def localTrail := if h < P.q then smallTrail O active D else DP.trace D O active D.sink

theorem local_recorded (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) :
    Recorded D O (localSolve D O active) (localTrail O active D) := by
  unfold localSolve localTrail
  split
  · exact small_recorded O active D bd hx
  · exact DP.recorded D O active bd

end GroupSteiner.Search
