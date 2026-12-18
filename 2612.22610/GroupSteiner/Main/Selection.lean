import GroupSteiner.Main.Trials

/-! Select the cheapest successful tree. The approximation is stated
against every feasible tree, so no optimum is needed as input. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] [DecidableEq G]
    (N : Network V E G)

def options : Finset (Finset E) :=
  if N.available = univ then
    if N.pending = ∅ then {N.span N.free}
    else N.levels.biUnion fun j => (N.candidate j).toFinset
  else ∅

def algorithm :=
  if h : N.options.Nonempty then some (exists_min_image N.options N.bill h).choose else none

theorem options_ok {S : Finset E} (h : S ∈ N.options) : N.Feasible S := by
  unfold options at h
  split at h
  · split at h
    · rename_i he
      rw [mem_singleton.mp h]
      exact (N.zero_case he).1
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact (N.candidate_spec j (Option.mem_toFinset.mp hj)).1
  · simp at h

theorem affordable {S : Finset E} (hf : N.Feasible S) :
    ∃ T ∈ N.options, N.bill T ≤ 2048*N.rounds*N.bill S := by
  rw [options,ite_eq_left (N.feasible_test.mpr ⟨S,hf⟩)]
  split
  · rename_i he
    exact ⟨_,mem_singleton_self _,(N.zero_case he).2.trans_le (Nat.zero_le _)⟩
  · rename_i he
    obtain ⟨j,hj,hl,hu⟩ := N.level_for (N.pending_low hf (ne_empty_iff_nonempty.mp he))
    obtain ⟨T,ht⟩ := N.trial_accept j hf hl
    have hm : N.candidate j = some (N.span (N.free ∪ T)) := by rw [candidate,ht]; rfl
    refine ⟨_,mem_biUnion.mpr ⟨j,hj,Option.mem_toFinset.mpr hm⟩,?_⟩
    apply (N.candidate_spec j hm).2.trans
    apply (Nat.mul_le_mul_left N.rounds (Nat.mul_le_mul_left 1024 hu)).trans_eq
    ring

theorem failure : N.algorithm = none ↔ ¬ ∃ S, N.Feasible S := by
  unfold algorithm
  split
  · rename_i h
    have hf : ∃ S, N.Feasible S := ⟨_,N.options_ok h.choose_spec⟩
    simp [hf]
  · rename_i h
    refine iff_of_true rfl ?_
    rintro ⟨S,hf⟩
    obtain ⟨T,ht,_⟩ := N.affordable hf
    exact h ⟨T,ht⟩

theorem result {T : Finset E} (h : N.algorithm = some T) :
    N.Feasible T ∧ ∀ S, N.Feasible S → N.bill T ≤ 2048*N.rounds*N.bill S := by
  unfold algorithm at h
  split at h
  · rename_i hn
    have he := (exists_min_image N.options N.bill hn).choose_spec
    rw [← Option.some.inj h]
    refine ⟨N.options_ok he.1,?_⟩
    intro S hf
    obtain ⟨U,hu,hc⟩ := N.affordable hf
    exact (he.2 U hu).trans hc
  · cases h

end GroupSteiner.Network
