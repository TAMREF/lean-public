import ATSP.PathNormalization
import ATSP.PathInitialWalks

/-! Transfer the constructed walk out of the positive optimal support.
The embedding keeps all vertices and maps arc labels to original labels;
its LP equality is the explicit normalization input. -/

namespace ATSP.Network

variable {V A E : Type} {G : Network V A} {H : Network V E}

/-- Relabel a walk through an endpoint-preserving arc map. This preserves
all visited vertices, including zero-arc endpoint visits, and the arc list. -/
theorem Walk.relabel_exists {u v : V} (P : G.Walk u v) (f : A → E)
    (ht : ∀ a, H.tail (f a) = G.tail a) (hh : ∀ a, H.head (f a) = G.head a) :
    ∃ Q : H.Walk u v, Q.arcs = P.arcs.map f ∧ Q.vertices = P.vertices := by
  have cast {a b a' b' : V} (Q : H.Walk a b) (ha : a = a') (hb : b = b') :
      ∃ R : H.Walk a' b', R.arcs = Q.arcs ∧ R.vertices = Q.vertices := by
    subst a' b'
    exact ⟨Q, rfl, rfl⟩
  induction P with
  | nil u => exact ⟨.nil u, rfl, rfl⟩
  | cons a P ih =>
    obtain ⟨Q, hqa, hqv⟩ := ih
    obtain ⟨Q', hq'a, hq'v⟩ := cast Q (hh a).symm rfl
    obtain ⟨R, hra, hrv⟩ := cast (.cons (f a) Q') (ht a) rfl
    refine ⟨R, ?_, ?_⟩
    · simpa only [Walk.arcs, List.map_cons, hq'a, hqa] using hra
    · simpa only [Walk.vertices, ht, hq'v, hqv] using hrv

variable [Fintype V] [Fintype A] [Fintype E]

omit [Fintype V] in
/-- A support embedding preserves an actual walk and its original cost.
Injectivity is part of the source model but is not needed for this direction. -/
theorem PathSupportEmbedding.lift_walk {c : A → ℝ} {d : E → ℝ} {s t : V}
    (J : PathSupportEmbedding G c H d s t) (P : H.Walk s t) :
    ∃ Q : G.Walk s t, Q.vertices = P.vertices ∧
      multisetCost c Q.counts = multisetCost d P.counts := by
  obtain ⟨Q, hqa, hqv⟩ := P.relabel_exists J.arc J.tail_eq J.head_eq
  refine ⟨Q, hqv, ?_⟩
  rw [Q.cost_eq_sum, P.cost_eq_sum, hqa, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact J.cost_eq a

omit [Fintype V] in
/-- The approximation bound is measured against the actual original path
relaxation, after lifting the produced spanning support walk. -/
theorem PathSupportEmbedding.transfer {c : A → ℝ} {d : E → ℝ} {s t : V}
    (J : PathSupportEmbedding G c H d s t) {ρ : ℝ}
    (h : ∃ P : H.Walk s t, (∀ v, v ∈ P.vertices) ∧
      multisetCost d P.counts ≤ ρ * H.pathLPValue d s t) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts ≤ ρ * G.pathLPValue c s t := by
  obtain ⟨P, hspan, hcost⟩ := h
  obtain ⟨Q, hv, hc⟩ := J.lift_walk P
  exact ⟨Q, fun v => hv ▸ hspan v, by rw [hc, ← J.lp_eq]; exact hcost⟩

end ATSP.Network
