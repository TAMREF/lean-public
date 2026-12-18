import ATSP.MergeCover
import ATSP.Passages

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

theorem counts_partition {Q E : Type} {K : Network Q E}
    (C : List K.Circuit) (p : K.Circuit → Bool) :
    (C.map Circuit.counts).sum =
      ((C.filter p).map Circuit.counts).sum +
      ((C.filter (fun P => !p P)).map Circuit.counts).sum := by
  induction C with
  | nil => simp
  | cons P C ih =>
    cases h : p P <;> simp [h, ih, add_left_comm, add_assoc]

theorem balanced_circuits {Q E : Type} [Fintype E] {K : Network Q E}
    (C : List K.Circuit) : K.Balanced (C.map Circuit.counts).sum := by
  induction C with
  | nil => intro v; simp [indegree, outdegree]
  | cons P C ih => exact K.balanced_add P.2.balanced ih

/-- The split circuits meeting the backbone are kept in their original order
and layers. The rest are decomposed into vertex-simple local circuits. -/
theorem merge_pruned_cover (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (rounding : BoundedCirculationRounding)
    (B : G.Backbone) (D : G.MergeCoverInput B) (H : A → ℕ)
    (hlocal : ∀ a, 0 < H a → D.rank (G.tail a) = D.rank (G.head a)) :
    ∃ (back : List G.coverSplit.Circuit) (loc : List G.Circuit),
      let F := coverProjection (back.map Circuit.counts).sum + (loc.map Circuit.counts).sum
      (∀ W, G.mergeShore B H W → 0 < G.incoming F W) ∧
      (∀ P ∈ loc, P.2.arcs ≠ [] ∧ P.2.vertexList.tail.Nodup ∧
        (∀ v ∈ P.2.vertices, v ∉ B.vertices) ∧
        (∀ a ∈ P.2.arcs, D.rank (G.tail a) = D.rank (G.head a)) ∧
        (∃ a ∈ P.2.arcs, ¬ G.weakReach (B.arcs + H) (G.tail a) (G.head a))) ∧
      (∀ a, 0 < coverProjection (back.map Circuit.counts).sum a →
        G.weakReach (B.arcs + F) B.root (G.tail a)) ∧
      (∀ v ∈ D.designated, G.indegree F v ≤ 4 ∧
        G.indegree (loc.map Circuit.counts).sum v ≤ 2 ∧
        ((∀ w ∈ B.vertices, ¬ G.weakReach F v w) → G.indegree F v ≤ 2)) ∧
      multisetCost D.objective F ≤ 2 * cost D.objective (fun a => (D.x a : ℝ)) ∧
      ∀ e, 0 < (back.map Circuit.counts).sum e → G.CoverSplitAllowed D.x D.rank B.vertices e := by
  classical
  obtain ⟨Y, C, -, hY, hcross, hneut, hdeg, hcost, hallowed⟩ :=
    G.merge_cover_call lp maxflow rounding B D H hlocal
  let backP (P : G.coverSplit.Circuit) : Bool :=
    decide (∃ w ∈ B.vertices, G.weakReach Y P.1.1 w)
  let back := C.filter backP
  let away := C.filter (fun P => !backP P)
  let B' := coverProjection (back.map Circuit.counts).sum
  let Y' := coverProjection (away.map Circuit.counts).sum
  have hy : Y = B' + Y' := by
    rw [hY, counts_partition C backP]
    funext a
    simp [B', Y', back, away, coverProjection]
    omega
  have hAway (a : A) (ha : 0 < Y' a) :
      ∀ w ∈ B.vertices, ¬ G.weakReach Y (G.tail a) w := by
    have hp : ∃ b : Bool, 0 < (away.map Circuit.counts).sum (.inl (a, b)) := by
      unfold Y' coverProjection at ha
      by_cases h : 0 < (away.map Circuit.counts).sum (.inl (a, false))
      · exact ⟨false, h⟩
      · exact ⟨true, by omega⟩
    obtain ⟨b, hb⟩ := hp
    obtain ⟨P, hP, hPa⟩ := circuit_of_positive away (.inl (a, b)) hb
    have hPt : (G.tail a, b) ∈ P.2.vertices := (P.2.endpoints_mem hPa).1
    have hr := G.coverRestored_vertices_connected (List.mem_filter.mp hP).1 P.2.start_mem hPt
    rw [← hY] at hr
    intro w hw hrw
    have ht : backP P = true := by simpa [backP] using ⟨w, hw, hr.trans hrw⟩
    simpa [ht] using (List.mem_filter.mp hP).2
  have hY' (a : A) : Y' a ≤ Y a := by rw [hy]; exact Nat.le_add_left _ _
  have hAwayEnds (a : A) (ha : 0 < Y' a) : G.tail a ∉ B.vertices ∧ G.head a ∉ B.vertices :=
    ⟨fun h => hAway a ha _ h .refl,
      fun h => hAway a ha _ h (G.weakReach_arc (ha.trans_le (hY' a)))⟩
  obtain ⟨Cs, hCs, hs⟩ := G.integral_vertex_simple_circuit_decomposition Y'
    (G.coverSplit_project_balanced _ (balanced_circuits away))
  let crosses (P : G.Circuit) : Bool :=
    decide (∃ a ∈ P.2.arcs, ¬ G.weakReach (B.arcs + H) (G.tail a) (G.head a))
  let kept := Cs.filter crosses
  let dropped := Cs.filter (fun P => !crosses P)
  let L := (kept.map Circuit.counts).sum
  let R := (dropped.map Circuit.counts).sum
  have hsplit : Y' = L + R := hCs.trans (counts_partition Cs crosses)
  have hF : Y = (B' + L) + R := by rw [hy, hsplit, add_assoc]
  have hle (a : A) : (B' + L) a ≤ Y a := by rw [hF]; exact Nat.le_add_right _ _
  have hlY (a : A) : L a ≤ Y' a := by rw [hsplit]; exact Nat.le_add_right _ _
  have hR (a : A) (ha : 0 < R a) :
      G.weakReach (B.arcs + H) (G.tail a) (G.head a) := by
    obtain ⟨P, hP, hp⟩ := circuit_of_positive dropped a ha
    have hn : crosses P = false := by simpa using (List.mem_filter.mp hP).2
    by_contra! hn'
    have hy : crosses P = true := by simpa [crosses] using ⟨a, hp, hn'⟩
    rw [hn] at hy
    contradiction
  have hBR (a : A) (ha : 0 < B' a) : ∃ w ∈ B.vertices, G.weakReach B' w (G.tail a) := by
    change 0 < coverProjection (back.map Circuit.counts).sum a at ha
    have hp : ∃ b : Bool, 0 < (back.map Circuit.counts).sum (.inl (a, b)) := by
      unfold coverProjection at ha
      by_cases h : 0 < (back.map Circuit.counts).sum (.inl (a, false))
      · exact ⟨false, h⟩
      · exact ⟨true, by omega⟩
    obtain ⟨b, hb⟩ := hp
    obtain ⟨P, hP, hPa⟩ := circuit_of_positive back (.inl (a, b)) hb
    have hPt : (G.tail a, b) ∈ P.2.vertices := (P.2.endpoints_mem hPa).1
    have hr := G.coverRestored_vertices_connected (List.mem_filter.mp hP).1 P.2.start_mem hPt
    rw [← hY] at hr
    obtain ⟨w, hw, hPw⟩ : ∃ w ∈ B.vertices, G.weakReach Y P.1.1 w := by
      simpa [backP] using (List.mem_filter.mp hP).2
    have hr' := G.weakReach_component ((G.weakReach_symm hPw).trans hr)
    have hsub (e : A) : G.componentArcs Y w e ≤ B' e := by
      unfold componentArcs
      split
      · rename_i he
        have hz : Y' e = 0 := Nat.eq_zero_of_not_pos fun h =>
          hAway e h w hw (G.weakReach_symm he)
        rw [hy]
        change B' e + Y' e ≤ B' e
        simp [hz]
      · exact Nat.zero_le _
    exact ⟨w, hw, G.weakReach_mono hsub hr'⟩
  refine ⟨back, kept, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨v, hv, rfl⟩ := hW
    have heq : G.incoming (B' + L) {u | G.weakReach (B.arcs + H) v u} =
        G.incoming Y {u | G.weakReach (B.arcs + H) v u} := by
      unfold incoming
      refine Finset.sum_congr rfl fun a _ => ?_
      split
      · rename_i ha
        have hz : R a = 0 := Nat.eq_zero_of_not_pos fun hp =>
          ha.1 (ha.2.trans (G.weakReach_symm (hR a hp)))
        conv_rhs => rw [hF]
        simp [hz]
      · rfl
    rw [heq]
    exact hcross _ ⟨v, hv, rfl⟩
  · intro P hP
    have hPC := (List.mem_filter.mp hP).1
    have hcr : ∃ a ∈ P.2.arcs, ¬ G.weakReach (B.arcs + H) (G.tail a) (G.head a) := by
      simpa [crosses] using (List.mem_filter.mp hP).2
    have harc (a : A) (ha : a ∈ P.2.arcs) : 0 < Y' a := by
      rw [hCs]
      exact ((P.2.counts_pos a).mpr ha).trans_le (circuit_count_le hPC a)
    obtain ⟨hne, -, hsimple⟩ := hs P hPC
    refine ⟨hne, hsimple, ?_, fun a ha => hneut a ((harc a ha).trans_le (hY' a)) (hAway a (harc a ha)), hcr⟩
    intro v hv
    obtain ⟨p, ⟨hp, he⟩, -⟩ := P.passage_at_vertex hne hsimple v hv
    have ha : p.1 ∈ P.2.arcs := by
      rw [← P.passages_in]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact he ▸ (hAwayEnds p.1 (harc p.1 ha)).2
  · intro a ha
    obtain ⟨w, hw, hr⟩ := hBR a ha
    exact (G.weakReach_add_left (B.reaches_vertex hw)).trans
      (G.weakReach_add_right (G.weakReach_add_left hr))
  · intro v hv
    have deg_mono {M N : A → ℕ} (h : ∀ a, M a ≤ N a) :
        G.indegree M v ≤ G.indegree N v := by
      apply Finset.sum_le_sum
      intro a _
      split <;> simp_all
    have hloc : G.indegree L v ≤ 2 := by
      by_cases hn : G.indegree L v = 0
      · simp [hn]
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      have hpos : 0 < L a ∧ G.head a = v := by
        by_cases he : G.head a = v <;> simp_all [Nat.pos_iff_ne_zero]
      have hYpos := (hpos.1.trans_le (hlY a)).trans_le (hY' a)
      have hv' (w) (hw : w ∈ B.vertices) : ¬ G.weakReach Y v w := fun hr =>
        hAway a (hpos.1.trans_le (hlY a)) w hw
          ((G.weakReach_arc hYpos).trans (hpos.2 ▸ hr))
      exact (deg_mono (fun a => (hlY a).trans (hY' a))).trans ((hdeg v hv).2 hv')
    refine ⟨(deg_mono hle).trans (hdeg v hv).1, hloc, ?_⟩
    intro haway
    change G.indegree (B' + L) v ≤ 2
    have he : G.indegree (B' + L) v = G.indegree L v := by
      unfold indegree
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : G.head a = v
      · have hz : B' a = 0 := Nat.eq_zero_of_not_pos fun hp => by
          obtain ⟨w, hw, hr⟩ := hBR a hp
          have hr' : G.weakReach (B' + L) w (G.tail a) := G.weakReach_add_left hr
          have he' := G.weakReach_arc (F := B' + L) (hp.trans_le (Nat.le_add_right ..))
          exact haway w hw (h ▸ G.weakReach_symm (hr'.trans he'))
        simp [h, hz]
      · simp [h]
    exact he ▸ hloc
  · have hnon : 0 ≤ multisetCost D.objective R := by
      apply Finset.sum_nonneg
      intro a _
      by_cases hr : 0 < R a
      · have hp : 0 < Y' a := by rw [hsplit]; exact hr.trans_le (Nat.le_add_left _ _)
        exact mul_nonneg (D.nonnegative a (hAwayEnds a hp).1 (hAwayEnds a hp).2) (by positivity)
      · simp [Nat.eq_zero_of_not_pos hr]
    rw [hF, multisetCost_add] at hcost
    linarith
  · intro e he
    apply hallowed e (he.trans_le ?_)
    rw [counts_partition C backP]
    exact Nat.le_add_right _ _

end ATSP.Network
