import DirectedSteiner.Lower.GroupNetwork

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Groups
open Rounding GroupSteiner

variable {V E K : Type} [Fintype V] [Fintype E] [Fintype K] [DecidableEq K]
  (I : Instance V E K)

set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

omit [Fintype V] [Fintype K] [DecidableEq K] in
private theorem change_root {r u v : V} (z : V) {S : Finset E}
    (h : (rooted I r).integral.Reach S u v) :
    (rooted I z).integral.Reach S u v := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  induction hc with
  | idle => exact .idle _
  | edge he hj => exact .edge he hj
  | join _ _ p q => exact p.join q

omit [DecidableEq K] in
private theorem start_at (g : K) {S : Finset E} (h : unrooted I S) :
    ∃ v, g ∈ I.groups v ∧ ∃ W, (rooted I v).feasible W ∧ W ⊆ S := by
  obtain ⟨r,U,hU,hg⟩ := h
  obtain ⟨v,hv,hgv⟩ := hg g
  let N := (rooted I v).integral
  have hc : N.Covers S univ := by
    intro j _
    obtain ⟨u,hu,hgu⟩ := hg j
    exact ⟨u,change_root I v ((hU.visits hv).symm.trans (hU.visits hu)),hgu⟩
  have hs := N.span_spec S
  exact ⟨v,hgv,N.span S,((rooted I v).feasible_iff _).mpr
    ⟨hs.1,N.span_covers S hc⟩,hs.2.1⟩

theorem unrooted_main (g : K) :
    (tryGroup I g = none ↔ ¬∃ S, unrooted I S) ∧
    ∀ T, tryGroup I g = some T → unrooted I T ∧ ∀ S, unrooted I S →
      (I.value T : ℝ) ≤ approxConstant * logFactor (Fintype.card V) * logFactor (Fintype.card K) *
        (I.value S : ℝ) := by
  let C := (univ.filter (fun v => g ∈ I.groups v)).biUnion
    fun r => (rooted I r).solve.toFinset
  have hc (T : Finset E) : T ∈ C ↔
      ∃ r, g ∈ I.groups r ∧ (rooted I r).solve = some T := by
    simp [C,Option.mem_def]
  have hs {T : Finset E} (ht : T ∈ C) : unrooted I T := by
    obtain ⟨r,_,hr⟩ := (hc _).mp ht
    exact ⟨r,((thm_main (rooted I r)).2.2 T hr).1⟩
  have ha {S : Finset E} (h : unrooted I S) :
      ∃ T ∈ C, (I.value T : ℝ) ≤ approxConstant * logFactor (Fintype.card V) *
        logFactor (Fintype.card K) * (I.value S : ℝ) := by
    obtain ⟨r,hr,W,hw,hsub⟩ := start_at I g h
    have hm := (thm_main (rooted I r)).2
    cases he : (rooted I r).solve with
    | none => exact (hm.1.mp he ⟨W,hw⟩).elim
    | some T =>
      refine ⟨T,(hc _).mpr ⟨r,hr,he⟩,((hm.2 T he).2 W hw).trans ?_⟩
      have hv : I.value W ≤ I.value S :=
        sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => I.nonneg e)
      apply mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hv)
      unfold logFactor
      positivity
  have eq : tryGroup I g = if h : C.Nonempty then
      some (exists_min_image C I.value h).choose else none := rfl
  rw [eq]
  by_cases hn : C.Nonempty
  · rw [dite_eq_left hn]
    have hmin := (exists_min_image C I.value hn).choose_spec
    constructor
    · exact ⟨fun he => (by cases he),fun h => (h ⟨_,hs hmin.1⟩).elim⟩
    · rintro T he
      obtain rfl := Option.some.inj he
      refine ⟨hs hmin.1,fun S hS => ?_⟩
      obtain ⟨U,hu,hb⟩ := ha hS
      exact (Rat.cast_le.mpr (hmin.2 U hu)).trans hb
  · rw [dite_eq_right hn]
    refine ⟨⟨?_,fun _ => rfl⟩,fun T he => by cases he⟩
    rintro _ ⟨S,hS⟩
    obtain ⟨T,hT,_⟩ := ha hS
    exact hn ⟨T,hT⟩

end DirectedSteiner.Groups
