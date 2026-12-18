import GroupSteiner.RecursiveSearch.RoundCost
import GroupSteiner.RecursiveSearch.RoundInvariant

/-! Lemma 5.1. Stop at the first successful tick, or after 4Q ticks.
The failure conclusion includes the actual requests and the original
record of every log, as needed for the next round. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

structure Output (E G : Type*) where
  groups : Finset G
  calls : Finset (Request E G)

variable {ι E G V : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [DecidableEq G]
    {P : Params} {h x t : ℕ} {D : DAG V E} {F : E → Family G}
    (U : ℕ) (active : Finset G) (O : Oracle P x h F) (w : ι → Plan E)

open GroupSteiner.Search.Frame

def prefixBest (s : Frame ι E G t) := bestSet (values s.prefixSet)

def successes : Finset ℕ :=
  (range P.T).filter fun j => Hit P x U (prefixBest (run U active O w j))

def cutoff := (insert P.T (successes U active O w)).min' (insert_nonempty _ _)

def finalFrame := run U active O w (cutoff U active O w)

def round : Output E G :=
  let s := finalFrame U active O w
  ⟨prefixBest s,s.calls⟩

theorem cutoff_le : cutoff U active O w ≤ P.T :=
  min'_le _ _ (mem_insert_self _ _)

theorem miss_all (hm : ¬ Hit P x U (round U active O w).groups) :
    cutoff U active O w = P.T ∧ ∀ j < P.T, ∀ i, ¬ Hit P x U ((run U active O w j).prefixSet i) := by
  have hc : cutoff U active O w ∈ insert P.T (successes U active O w) := min'_mem _ _
  have he : cutoff U active O w = P.T :=
    (mem_insert.mp hc).resolve_right (fun h => hm (mem_filter.mp h).2)
  refine ⟨he,?_⟩
  intro j hj i hit
  have hh : j ∈ successes U active O w := mem_filter.mpr ⟨mem_range.mpr hj,
    hit.trans (Nat.mul_le_mul_left _ (le_bestSet (in_values _ i)))⟩
  have hh' : cutoff U active O w ≤ j := min'_le _ _ (mem_insert_of_mem hh)
  omega

variable {U active O w}

omit [LinearOrder ι] in
theorem feasible_best {s : Frame ι E G t} (v : ∀ i, Valid P D (w i))
    (H : Sound D O active U w s) :
    Solution D F (prefixBest s) ∧ prefixBest s ⊆ active := by
  unfold prefixBest
  rcases bestSet_mem (values s.prefixSet) with he|he
  · rw [he]
    exact ⟨⟨_,(v (Classical.arbitrary ι)).path,Covers.blank _ _⟩,empty_subset _⟩
  · obtain ⟨i,hi⟩ := mem_values.mp he
    rw [← hi]
    exact ⟨(H.legal i).solution,(H.legal i).sub⟩

variable [Fintype E]

omit [LinearOrder ι] in
theorem weight_bound {s : Frame ι E G t} (bd : D.Bounds P h) (v : ∀ i, Valid P D (w i))
    (H : Sound D O active U w s) : weight s.calls ≤ P.r := by
  apply H.kraft.trans
  apply Law.le_of_le
  intro i _
  have h := bd.short (v i).path
  rw [List.length_map] at h
  exact_mod_cast (H.schedule i).length_le.trans h

def Failure (P : Params) (O : Oracle P x h F) (active : Finset G) (U : ℕ)
    (w : ι → Plan E) (s : Frame ι E G t) :=
  (∀ i, slots (s.track i).book = w i ∧ Logged O active (s.track i).book ∧
    P.Q * gains (s.track i).book ≤ (x+2)*U) ∧
  4 * (∑ i, score P U (s.track i).book) ≤ A*h * (P.Q*U) * Fintype.card ι

theorem failed_at (bd : D.Bounds P h) (v : ∀ i, Valid P D (w i)) (hu : 0 < U)
    (hx : x+A*h ≤ P.L)
    (hz : ∀ j < P.T, (values (stream U active O w j)).card ≤ P.letters h)
    (n : ℕ) (e : n = P.T)
    (miss : ∀ i, ¬ Hit P x U ((run U active O w n).prefixSet i)) :
    Failure P O active U w (run U active O w n) := by
  subst n
  have H := run_sound (O:=O) (active:=active) v hu P.T
  have fin (i : ι) := (H.schedule i).finish (v i)
    ((H.legal i).clock_bound bd hu (by omega) (miss i))
  exact ⟨fun i => ⟨(fin i).2.2,H.logged i,(H.legal i).logged_bound bd hu (miss i)⟩,
    total_score H bd.lower (fun i => (fin i).2.1) hz⟩

/-- Both estimates are in integer units. Dividing the last inequality by
4 times the number of rows and by UQ gives exactly the mean charge. -/
theorem one_round (O : Oracle P x h F) (bd : D.Bounds P h) (v : ∀ i, Valid P D (w i))
    (active : Finset G) (hu : 0 < U) (hx : x+A*h ≤ P.L) :
    let r := round U active O w
    let l := fun i => ((finalFrame U active O w).track i).book
    Solution D F r.groups ∧ r.groups ⊆ active ∧ weight r.calls ≤ P.r ∧
    (¬ Hit P x U r.groups →
      (∀ i, slots (l i) = w i ∧ Logged O active (l i) ∧ P.Q * gains (l i) ≤ (x+2)*U) ∧
      4 * (∑ i, score P U (l i)) ≤ A*h * (P.Q*U) * Fintype.card ι) := by
  have H : Sound D O active U w (finalFrame U active O w) := run_sound v hu _
  have hb := feasible_best v H
  refine ⟨hb.1,hb.2,weight_bound bd v H,?_⟩
  intro hm
  obtain ⟨he,hall⟩ := miss_all U active O w hm
  have miss (i : ι) : ¬ Hit P x U ((finalFrame U active O w).prefixSet i) :=
    fun hi => hm (hi.trans (Nat.mul_le_mul_left _ (le_bestSet (in_values _ i))))
  have hz (j : ℕ) (hj : j < P.T) :
      (values (stream U active O w j)).card ≤ P.letters h :=
    (run_sound (O:=O) (active:=active) v hu j).alphabet bd v hu (by omega) (hall j hj)
  exact failed_at bd v hu hx hz _ he miss

end GroupSteiner.Search
