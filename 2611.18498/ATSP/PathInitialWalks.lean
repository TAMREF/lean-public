import ATSP.ComponentWalk

/-! The two initial walks used by the path transfer. These constructions use
actual walks and per-component routes; no completion or approximation bound
is assumed. Endpoint charges cancel against the intervening original arcs. -/

open scoped BigOperators

namespace ATSP.Network

variable {V A : Type} [Fintype A] {G : Network V A}

namespace Walk

/-- Traverse a specified middle path, with a route on either side. The
nonnegative charges at its two ports can be dropped from the upper bound. -/
theorem through_path {rank : V → ℕ} {u v x y : V}
    (c : A → ℝ) (d e : V → ℝ)
    (hn : ∀ z, 0 ≤ e z)
    (hd : ∀ z z', rank z = rank z' → d z = d z')
    (connect : ∀ z z', rank z = rank z' →
      ∃ P : G.Walk z z', multisetCost c P.counts ≤ d z - e z - e z')
    (P : G.Walk u v) (huv : rank u = rank v)
    (hP : multisetCost c P.counts ≤ d u - e u - e v)
    (hx : rank x = rank u) (hy : rank y = rank u) :
    ∃ Q : G.Walk x y, P.vertices ⊆ Q.vertices ∧
      multisetCost c Q.counts ≤ 3 * d x - e x - e y := by
  obtain ⟨R, hR⟩ := connect x u hx
  obtain ⟨S, hS⟩ := connect v y (huv.symm.trans hy.symm)
  refine ⟨R.append (P.append S), ?_, ?_⟩
  · simp only [vertices_append]
    exact fun _ hz => Or.inr (Or.inl hz)
  · simp only [cost_append]
    rw [hd u x hx.symm] at hP
    rw [hd v x (huv.symm.trans hx.symm)] at hS
    linarith [hn u, hn v]

/-- Two original paths are retained by alternating their within-component
order. The extra cost is one connector allowance per component. -/
theorem keep_two_paths {rank : V → ℕ} {s t : V}
    (c : A → ℝ) (d : ℕ → ℝ) (hn : ∀ a, 0 ≤ c a)
    (hadj : ∀ a, rank (G.head a) = rank (G.tail a) ∨
      rank (G.head a) = rank (G.tail a) + 1)
    (connect : ∀ x y, rank x = rank y →
      ∃ P : G.Walk x y, multisetCost c P.counts ≤ d (rank x))
    (P₁ P₂ : G.Walk s t) :
    ∃ Q : G.Walk s t, P₁.vertices ∪ P₂.vertices ⊆ Q.vertices ∧
      multisetCost c Q.counts ≤ multisetCost c P₁.counts + multisetCost c P₂.counts +
        ∑ i ∈ Finset.Ico (rank s) (rank t + 1), d i := by
  obtain ⟨C₁, h₁⟩ := P₁.component_decomposition G (fun a _ => hadj a)
  obtain ⟨C₂, h₂⟩ := P₂.component_decomposition G (fun a _ => hadj a)
  simpa [h₁, h₂] using C₁.keep_both c d hn connect C₂ rfl

omit [Fintype A] in
/-- An actual support path visits each component between its endpoints. -/
theorem visits_rank {rank : V → ℕ} {s t : V} (P : G.Walk s t)
    (hadj : ∀ a ∈ P.arcs, rank (G.head a) = rank (G.tail a) ∨
      rank (G.head a) = rank (G.tail a) + 1)
    {i : ℕ} (hlo : rank s ≤ i) (hhi : i ≤ rank t) :
    ∃ z ∈ P.vertices, rank z = i := by
  obtain ⟨C, hC⟩ := P.component_decomposition G hadj
  simpa [hC] using C.visits_rank hlo hhi

end Walk

namespace ComponentWalk

/-- Replace each internal section by a route through its prescribed middle
path. Intercomponent arcs retain their full cost, which is canceled by the
endpoint credits of the adjacent sections. -/
theorem replace_sections {rank : V → ℕ} {u v : V}
    (c : A → ℝ) (budget : ℕ → ℝ) (e : V → ℝ) (retained : ℕ → Set V)
    (hbetween : ∀ a, rank (G.head a) ≠ rank (G.tail a) →
      c a ≤ e (G.tail a) + e (G.head a))
    (supply : ∀ x y, rank x = rank y →
      ∃ P : G.Walk x y, retained (rank x) ⊆ P.vertices ∧
        multisetCost c P.counts ≤ budget (rank x) - e x - e y)
    (C : G.ComponentWalk rank u v) :
    ∃ Q : G.Walk u v,
      (∀ i, rank u ≤ i → i ≤ rank v → retained i ⊆ Q.vertices) ∧
      multisetCost c Q.counts ≤
        (∑ i ∈ Finset.Ico (rank u) (rank v + 1), budget i) - e u - e v := by
  induction C with
  | @last u v P hP =>
    have hv := hP _ P.end_mem
    obtain ⟨Q, hQ, hcost⟩ := supply _ _ hv.symm
    refine ⟨Q, ?_, ?_⟩
    · intro i hlo hhi
      have hi : i = rank u := by omega
      simpa [hi] using hQ
    · simpa [hv] using hcost
  | @step u v a P hP ha C ih =>
    obtain ⟨Q, hQ, hcost⟩ := ih
    have hend := hP _ P.end_mem
    obtain ⟨R, hR, hprice⟩ := supply u (G.tail a) hend.symm
    refine ⟨R.append (.cons a Q), ?_, ?_⟩
    · intro i hlo hhi z hz
      rw [Walk.vertices_append]
      by_cases hi : i = rank u
      · exact Or.inl (hR (hi ▸ hz))
      · exact Or.inr (Or.inr (hQ i (by omega) hhi hz))
    · rw [Walk.cost_append, Walk.cost_cons]
      have hsum : (∑ i ∈ Finset.Ico (rank u) (rank v + 1), budget i) =
          budget (rank u) + ∑ i ∈ Finset.Ico (rank (G.head a)) (rank v + 1), budget i := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by have hr := C.rank_le; omega), ha]
      rw [hsum]
      have hcostarc := hbetween a (by omega)
      linarith

end ComponentWalk
end ATSP.Network
