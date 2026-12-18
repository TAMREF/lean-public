import ATSP.Approximation
import ATSP.Passages
import Mathlib.Data.List.Dedup

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype A] (G : Network V A)

private theorem closed_walk_subtraction {F : A → ℕ} (hF : G.Balanced F)
    {r : V} (P : G.Walk r r) (hle : ∀ a, P.counts a ≤ F a) :
    G.Balanced (fun a => F a - P.counts a) := by
  let D := fun a => F a - P.counts a
  have hsplit : F = P.counts + D := funext fun a => (Nat.add_sub_of_le (hle a)).symm
  have hadd (endpt : A → V) (v : V) :
      (∑ a, if endpt a = v then (P.counts + D) a else 0) =
      (∑ a, if endpt a = v then P.counts a else 0) +
        ∑ a, if endpt a = v then D a else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split <;> rfl
  intro v
  have h := hF v
  rw [hsplit] at h
  have hP := P.balanced v
  unfold indegree outdegree at *
  rw [hadd, hadd] at h
  change (∑ a, if G.head a = v then D a else 0) = (∑ a, if G.tail a = v then D a else 0)
  omega

omit [Fintype A] in
private theorem vertices_of_full_support {F : A → ℕ} {r : V}
    (P : G.Walk r r) (hspan : ∀ v, G.weakReach F r v)
    (hcovered : ∀ a, 0 < F a → (G.tail a ∈ P.vertices ∨ G.head a ∈ P.vertices) →
      0 < P.counts a) :
    ∀ v, v ∈ P.vertices := by
  intro v
  induction hspan v with
  | refl => exact P.start_mem
  | tail _ hstep ih =>
    obtain ⟨a, ha, h | h⟩ := hstep
    · exact h.2 ▸ (P.endpoints_mem ((P.counts_pos a).mp (hcovered a ha (Or.inl (h.1 ▸ ih))))).2
    · exact h.2 ▸ (P.endpoints_mem ((P.counts_pos a).mp (hcovered a ha (Or.inr (h.1 ▸ ih))))).1

/-- Splice the remaining circuits into a closed walk until it uses every
arc occurrence of the connected Eulerian multigraph. -/
theorem Tour.euler_walk [Fintype V] {F : A → ℕ} (hF : G.Tour F) :
    ∃ r : V, ∃ P : G.Walk r r, P.counts = F ∧ ∀ v, v ∈ P.vertices := by
  obtain ⟨hbal, r, hspan⟩ := hF
  have extend (P : G.Walk r r) (hle : ∀ a, P.counts a ≤ F a) :
      ∃ Q : G.Walk r r, Q.counts = F := by
    induction P using (measure (fun P : G.Walk r r => ∑ a, (F a - P.counts a))).wf.induction with
    | h P ih =>
      by_cases hfull : P.counts = F
      · exact ⟨P, hfull⟩
      let D : A → ℕ := fun a => F a - P.counts a
      have htouch : ∃ a, 0 < D a ∧ (G.tail a ∈ P.vertices ∨ G.head a ∈ P.vertices) := by
        by_contra hn
        have hv : ∀ v, v ∈ P.vertices := G.vertices_of_full_support P hspan (fun a ha h => by
          have hz : D a = 0 := Nat.eq_zero_of_not_pos (fun hp => hn ⟨a, hp, h⟩)
          change F a - P.counts a = 0 at hz
          omega)
        apply hfull
        funext a
        have hz : D a = 0 := Nat.eq_zero_of_not_pos (fun hp => hn ⟨a, hp, Or.inl (hv _)⟩)
        change F a - P.counts a = 0 at hz
        exact le_antisymm (hle a) (Nat.sub_eq_zero_iff_le.mp hz)
      obtain ⟨a, ha, htouch⟩ := htouch
      obtain ⟨C, hC⟩ := G.integral_circuit_decomposition D (G.closed_walk_subtraction hbal P hle)
      obtain ⟨Q, hQ, hqa⟩ := circuit_of_positive C a (hC ▸ ha)
      have common : (P.vertices ∩ Q.2.vertices).Nonempty := by
        rcases htouch with h | h
        · exact ⟨G.tail a, h, (Q.2.endpoints_mem hqa).1⟩
        · exact ⟨G.head a, h, (Q.2.endpoints_mem hqa).2⟩
      obtain ⟨v, hvP, hvQ⟩ := common
      obtain ⟨p₁, p₂, hP, -, -⟩ := P.split_at_vertex hvP
      obtain ⟨q₁, q₂, hQ', -, -⟩ := Q.2.split_at_vertex hvQ
      let R := p₁.append ((q₂.append q₁).append p₂)
      have hPcnt : P.counts = p₁.counts + p₂.counts := by
        rw [← Walk.counts_append]
        funext e
        simp [Walk.counts, Walk.arcs_append, hP]
      have hQcnt : Q.counts = q₁.counts + q₂.counts := by
        rw [← Walk.counts_append]
        funext e
        change Q.2.counts e = _
        simp [Walk.counts, Walk.arcs_append, hQ']
      have hR : R.counts = P.counts + Q.counts := by
        simp [R, Walk.counts_append, hPcnt, hQcnt, add_comm, add_left_comm]
      have hQle (e : A) : Q.counts e ≤ D e := hC.symm ▸ circuit_count_le hQ e
      have hRle (e : A) : R.counts e ≤ F e := by
        rw [hR]
        have h := hQle e
        change Q.counts e ≤ F e - P.counts e at h
        change P.counts e + Q.counts e ≤ F e
        have hh := hle e
        omega
      have hlt : (∑ e, (F e - R.counts e)) < ∑ e, (F e - P.counts e) := by
        apply Finset.sum_lt_sum
        · intro e _
          rw [hR]
          exact Nat.sub_le_sub_left (Nat.le_add_right ..) _
        · refine ⟨a, Finset.mem_univ _, ?_⟩
          have hpos := (Q.2.counts_pos a).mpr hqa
          rw [hR]
          change F a - (P.counts a + Q.counts a) < F a - P.counts a
          change 0 < F a - P.counts a at ha
          change 0 < Q.counts a at hpos
          omega
      exact ih R hlt hRle
  obtain ⟨P, hP⟩ := extend (.nil r) (by intro a; simp [Walk.counts, Walk.arcs])
  refine ⟨r, P, hP, G.vertices_of_full_support P hspan ?_⟩
  intro a ha _
  rwa [hP]

/-- The cost of an ordered list of interior visits, including the arcs
from the starting vertex and to the ending vertex. -/
def metricRouteCost (d : V → V → ℝ) (start : V) : List V → V → ℝ
  | [], finish => d start finish
  | v :: l, finish => d start v + metricRouteCost d v l finish

private theorem metricRouteCost_sublist (d : V → V → ℝ)
    (htri : ∀ u v w, d u w ≤ d u v + d v w) {l l' : List V} (h : l.Sublist l') :
    ∀ u v, metricRouteCost d u l v ≤ metricRouteCost d u l' v := by
  induction h with
  | slnil => exact fun _ _ => le_rfl
  | @cons l l' a h ih =>
    intro u v
    apply (ih u v).trans
    cases l' with
    | nil => exact htri u a v
    | cons b rest =>
      simp only [metricRouteCost]
      linarith [htri u a b]
  | @cons_cons l l' a h ih =>
    intro u v
    exact add_le_add_right (ih a v) (d u a)

private theorem metricRouteCost_walk (d : V → V → ℝ) (hdiag : ∀ v, d v v = 0)
    {u v : V} (P : G.Walk u v) :
    metricRouteCost d u (P.arcs.map G.head) v =
      multisetCost (fun a => d (G.tail a) (G.head a)) P.counts := by
  rw [P.multisetCost_eq_arc_sum]
  induction P with
  | nil => simp [metricRouteCost, Walk.arcs, hdiag]
  | cons a P ih =>
    simp only [metricRouteCost, Walk.arcs, List.map_cons, List.sum_cons, ih]

/-- Shortcut an Eulerian output in a complete directed metric. The list
specifies an actual Hamiltonian order rooted at its separately given start. -/
theorem Tour.metric_shortcut [Fintype V] {F : A → ℕ} (hF : G.Tour F) (d : V → V → ℝ)
    (hdiag : ∀ v, d v v = 0) (htri : ∀ u v w, d u w ≤ d u v + d v w) :
    ∃ (r : V) (visits : List V), visits.Nodup ∧ r ∉ visits ∧
      (∀ v, v = r ∨ v ∈ visits) ∧
      metricRouteCost d r visits r ≤ multisetCost (fun a => d (G.tail a) (G.head a)) F := by
  obtain ⟨r, P, hP, hspan⟩ := Tour.euler_walk G hF
  let l := P.arcs.map G.head
  let visits := (l.filter (fun v => decide (v ≠ r))).dedup
  have hsub : visits.Sublist l := (List.dedup_sublist _).trans List.filter_sublist
  refine ⟨r, visits, List.nodup_dedup _, ?_, ?_, ?_⟩
  · simp [visits]
  · intro v
    by_cases he : v = r
    · exact Or.inl he
    · apply Or.inr
      have hv := (P.mem_vertexList v).mpr (hspan v)
      rw [P.vertexList_eq_heads] at hv
      exact List.mem_dedup.mpr (List.mem_filter.mpr
        ⟨(List.mem_cons.mp hv).resolve_left he, by simpa using he⟩)
  · rw [← hP, ← G.metricRouteCost_walk d hdiag P]
    exact metricRouteCost_sublist d htri hsub r r

end

end ATSP.Network
