import ATSP.CoverPrice
import Mathlib.Algebra.BigOperators.Intervals

/-! Decompose an actual support walk along an ordered component chain.
The representation is derived from the arc rank condition, rather than
added to the external path-normalization assumptions. -/

namespace ATSP.Network

variable {V A : Type} (G : Network V A)

/-- A walk has one internal section in each consecutive component it visits. -/
inductive ComponentWalk (rank : V → ℕ) : V → V → Type _
  | last {u v : V} (part : G.Walk u v)
      (internal : ∀ z ∈ part.vertices, rank z = rank u) :
      ComponentWalk rank u v
  | step {u v : V} (arc : A) (part : G.Walk u (G.tail arc))
      (internal : ∀ z ∈ part.vertices, rank z = rank u)
      (forward : rank (G.head arc) = rank u + 1)
      (rest : ComponentWalk rank (G.head arc) v) :
      ComponentWalk rank u v

namespace ComponentWalk

variable {G} {rank : V → ℕ} {u v : V}

def flatten : {u v : V} → G.ComponentWalk rank u v → G.Walk u v
  | _, _, .last P _ => P
  | _, _, .step a P _ _ Q => P.append (.cons a Q.flatten)

/-- A same-component first arc is absorbed into the first internal section. -/
def prepend (a : A) (Q : G.ComponentWalk rank (G.head a) v)
    (h : rank (G.tail a) = rank (G.head a)) : G.ComponentWalk rank (G.tail a) v := by
  cases Q with
  | last P hP =>
    exact .last (.cons a P) (fun z hz => hz.elim (fun hz => hz ▸ rfl)
      (fun hz => (hP z hz).trans h.symm))
  | step b P hP hb Q =>
    exact .step b (.cons a P) (fun z hz => hz.elim (fun hz => hz ▸ rfl)
      (fun hz => (hP z hz).trans h.symm)) (by omega) Q

theorem flatten_prepend (a : A) (Q : G.ComponentWalk rank (G.head a) v)
    (h : rank (G.tail a) = rank (G.head a)) :
    (Q.prepend a h).flatten = .cons a Q.flatten := by
  cases Q <;> rfl

theorem rank_le (C : G.ComponentWalk rank u v) : rank u ≤ rank v := by
  induction C with
  | last P hP => exact (hP _ P.end_mem).symm.le
  | step a P hP ha Q ih => omega

end ComponentWalk

/-- Adjacent-component support arcs suffice to decompose any actual walk.
Flattening preserves the walk itself, hence also all arc occurrences and visits. -/
theorem Walk.component_decomposition {rank : V → ℕ} {u v : V}
    (P : G.Walk u v)
    (harcs : ∀ a ∈ P.arcs,
      rank (G.head a) = rank (G.tail a) ∨ rank (G.head a) = rank (G.tail a) + 1) :
    ∃ C : G.ComponentWalk rank u v, C.flatten = P := by
  induction P with
  | nil u =>
    exact ⟨.last (.nil u) (fun z hz => hz ▸ rfl), rfl⟩
  | cons a P ih =>
    obtain ⟨C, hC⟩ := ih (fun b hb => harcs b (List.mem_cons_of_mem _ hb))
    rcases harcs a (List.mem_cons_self ..) with hsame | hnext
    · refine ⟨C.prepend a hsame.symm, ?_⟩
      rw [ComponentWalk.flatten_prepend, hC]
    · refine ⟨.step a (.nil _) (fun z hz => hz ▸ rfl) hnext C, ?_⟩
      change Walk.cons a C.flatten = Walk.cons a P
      rw [hC]


open scoped BigOperators

namespace Walk

variable {G} [Fintype A] {u v w : V}

theorem cost_append (P : G.Walk u v) (Q : G.Walk v w) (c : A → ℝ) :
    multisetCost c (P.append Q).counts =
      multisetCost c P.counts + multisetCost c Q.counts := by
  rw [counts_append, multisetCost_add]

theorem cost_cons (a : A) (P : G.Walk (G.head a) v) (c : A → ℝ) :
    multisetCost c (Walk.cons a P).counts = c a + multisetCost c P.counts := by
  rw [(Walk.cons a P).cost_eq_sum, P.cost_eq_sum]
  rfl

end Walk

namespace ComponentWalk

variable {G} {rank : V → ℕ} {u v w : V}

theorem vertices_step (a : A) (P : G.Walk u (G.tail a))
    (hP : ∀ z ∈ P.vertices, rank z = rank u)
    (ha : rank (G.head a) = rank u + 1) (C : G.ComponentWalk rank (G.head a) v) :
    (ComponentWalk.step a P hP ha C).flatten.vertices = P.vertices ∪ C.flatten.vertices := by
  simp only [flatten, Walk.vertices_append, Walk.vertices]
  ext z
  constructor
  · rintro (hz | hz | hz)
    · exact Or.inl hz
    · exact Or.inl (hz ▸ P.end_mem)
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inr hz)

/-- A component walk visits every rank between its endpoints. -/
theorem visits_rank (C : G.ComponentWalk rank u v) {i : ℕ}
    (hlo : rank u ≤ i) (hhi : i ≤ rank v) :
    ∃ z ∈ C.flatten.vertices, rank z = i := by
  induction C with
  | last P hP =>
    have hv := hP _ P.end_mem
    exact ⟨_, P.start_mem, by omega⟩
  | @step u v a P hP ha C ih =>
    by_cases hi : i = rank u
    · exact ⟨_, by rw [vertices_step]; exact Or.inl P.start_mem, hi.symm⟩
    · obtain ⟨z, hz, he⟩ := ih (by omega) hhi
      exact ⟨z, by rw [vertices_step]; exact Or.inr hz, he⟩

/-- Alternate the two paths' order in consecutive components. The original
intercomponent arc belonging to the second section is retained at each step.
Every vertex of both paths survives, and only one connector is paid per rank. -/
theorem keep_both [Fintype A] (c : A → ℝ) (d : ℕ → ℝ)
    (hn : ∀ a, 0 ≤ c a)
    (connect : ∀ x y, rank x = rank y →
      ∃ P : G.Walk x y, multisetCost c P.counts ≤ d (rank x))
    (C₁ : G.ComponentWalk rank u v) (C₂ : G.ComponentWalk rank w v)
    (hw : rank w = rank u) :
    ∃ Q : G.Walk u v, C₁.flatten.vertices ∪ C₂.flatten.vertices ⊆ Q.vertices ∧
      multisetCost c Q.counts ≤ multisetCost c C₁.flatten.counts +
        multisetCost c C₂.flatten.counts + ∑ j ∈ Finset.Ico (rank u) (rank v + 1), d j := by
  induction h : rank v - rank u using Nat.strong_induction_on generalizing u w with
  | h n ih =>
    cases C₁ with
    | last P₁ hp₁ =>
      have hv := hp₁ _ P₁.end_mem
      cases C₂ with
      | last P₂ hp₂ =>
        obtain ⟨R, hR⟩ := connect v w (hv.trans hw.symm)
        refine ⟨P₁.append (R.append P₂), ?_, ?_⟩
        · simp only [flatten, Walk.vertices_append]
          exact Set.union_subset (fun _ hz => Or.inl hz) (fun _ hz => Or.inr (Or.inr hz))
        · simp only [flatten, Walk.cost_append]
          have hsum : (∑ j ∈ Finset.Ico (rank u) (rank v + 1), d j) = d (rank u) := by
            simp [hv]
          rw [hsum, hv] at *
          linarith
      | step b P₂ hp₂ hb C₂ =>
        have hr := C₂.rank_le
        omega
    | step a P₁ hp₁ ha C₁ =>
      cases C₂ with
      | last P₂ hp₂ =>
        have hv := hp₂ _ P₂.end_mem
        have hr := C₁.rank_le
        omega
      | step b P₂ hp₂ hb C₂ =>
        have he : rank (G.head b) = rank (G.head a) := by omega
        have hsmall : rank v - rank (G.head b) < n := by
          have hr := C₂.rank_le
          omega
        obtain ⟨Q, hQ, hcost⟩ := ih _ hsmall C₂ C₁ he.symm rfl
        obtain ⟨R, hR⟩ := connect (G.tail a) w ((hp₁ _ P₁.end_mem).trans hw.symm)
        refine ⟨P₁.append (R.append (P₂.append (.cons b Q))), ?_, ?_⟩
        · rw [vertices_step, vertices_step]
          simp only [Walk.vertices_append, Walk.vertices]
          intro z hz
          rcases hz with (hz | hz) | (hz | hz)
          · exact Or.inl hz
          · exact Or.inr (Or.inr (Or.inr (Or.inr (hQ (Or.inr hz)))))
          · exact Or.inr (Or.inr (Or.inl hz))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (hQ (Or.inl hz)))))
        · simp only [flatten, Walk.cost_append, Walk.cost_cons] at *
          have hsum : (∑ j ∈ Finset.Ico (rank u) (rank v + 1), d j) =
              d (rank u) + ∑ j ∈ Finset.Ico (rank (G.head b)) (rank v + 1), d j := by
            rw [Finset.sum_eq_sum_Ico_succ_bot (by have hr := C₂.rank_le; omega)]
            have hnext : rank (G.head b) = rank u + 1 := by omega
            rw [hnext]
          rw [hsum]
          rw [hp₁ _ P₁.end_mem] at hR
          linarith [hn a]

end ComponentWalk
end ATSP.Network
