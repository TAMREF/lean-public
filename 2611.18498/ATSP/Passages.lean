import ATSP.CoverDegree

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} {G : Network V A}

/-- One occurrence of an incoming arc followed by its outgoing arc.
The list closes the last occurrence back to the first. -/
private def closePorts (first : A) : A → List A → List (A × A)
  | prev, [] => [(prev, first)]
  | prev, a :: rest => (prev, a) :: closePorts first a rest

def Circuit.passages (C : G.Circuit) : List (A × A) :=
  match C.2.arcs with
  | [] => []
  | a :: rest => closePorts a a rest

private theorem closePorts_in (first prev : A) (l : List A) :
    (closePorts first prev l).map Prod.fst = prev :: l := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih => simp [closePorts, ih]

private theorem closePorts_out (first prev : A) (l : List A) :
    (closePorts first prev l).map Prod.snd = l ++ [first] := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih => simp [closePorts, ih]

theorem Circuit.passages_in (C : G.Circuit) : C.passages.map Prod.fst = C.2.arcs := by
  unfold Circuit.passages
  split <;> rename_i he
  · simp [he]
  · rw [he]
    exact closePorts_in ..

theorem Circuit.passages_out (C : G.Circuit) :
    C.passages.map Prod.snd = C.2.arcs.tail ++ C.2.arcs.take 1 := by
  unfold Circuit.passages
  split <;> rename_i he
  · simp [he]
  · rw [he]
    exact closePorts_out ..

theorem Circuit.passages_map_labels {Q E : Type} {K : Network Q E}
    (C : G.Circuit) (D : K.Circuit) (f : A → E) (h : C.2.arcs.map f = D.2.arcs) :
    D.passages = C.passages.map (fun p => (f p.1, f p.2)) := by
  have close (first prev : A) (l : List A) :
      closePorts (f first) (f prev) (l.map f) =
        (closePorts first prev l).map (fun p => (f p.1, f p.2)) := by
    induction l generalizing prev with
    | nil => rfl
    | cons a l ih => simp [closePorts, ih]
  unfold Circuit.passages
  rw [← h]
  cases C.2.arcs with
  | nil => rfl
  | cons a l => exact close a a l

private theorem closePorts_adjacent {u v : V} (P : G.Walk u v) (first prev : A)
    (hfirst : G.tail first = v) (hprev : G.head prev = u) :
    ∀ e ∈ closePorts first prev P.arcs, G.head e.1 = G.tail e.2 := by
  induction P generalizing prev with
  | nil u =>
    intro e he
    have h : e = (prev, first) := List.mem_singleton.mp he
    subst e
    exact hprev.trans hfirst.symm
  | cons a P ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hprev
    · exact ih a hfirst rfl e he

theorem Circuit.passages_adjacent (C : G.Circuit) :
    ∀ e ∈ C.passages, G.head e.1 = G.tail e.2 := by
  obtain ⟨u, P⟩ := C
  generalize h : u = v at P
  cases P with
  | nil => simp [Circuit.passages, Walk.arcs]
  | cons a P =>
    intro e he
    exact closePorts_adjacent P a a rfl rfl e he

theorem Circuit.passage_vertices (C : G.Circuit) :
    (C.passages.map (fun p => G.head p.1)) = C.2.vertexList.tail := by
  have hm : C.passages.map (fun p => G.head p.1) =
      (C.passages.map Prod.fst).map G.head := List.map_map.symm
  rw [hm, C.passages_in, C.2.vertexList_eq_heads]
  rfl

theorem Circuit.passage_exists (C : G.Circuit) (hne : C.2.arcs ≠ [])
    {v : V} (hv : v ∈ C.2.vertices) :
    ∃ p ∈ C.passages, G.head p.1 = v := by
  obtain ⟨a, ha, he⟩ := C.2.closed_head hv hne
  rw [← C.passages_in] at ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact ⟨p, hp, he⟩

/-- A simple circuit uses each visited vertex once when read cyclically. -/
theorem Circuit.passage_at_vertex (C : G.Circuit) (hne : C.2.arcs ≠ [])
    (hs : C.2.vertexList.tail.Nodup) (v : V) (hv : v ∈ C.2.vertices) :
    ∃! e : A × A, e ∈ C.passages ∧ G.head e.1 = v := by
  obtain ⟨e, he, hv⟩ := C.passage_exists hne hv
  rw [← C.passage_vertices] at hs
  have hinj := List.inj_on_of_nodup_map hs
  exact ⟨e, ⟨he, hv⟩, fun f hf => hinj hf.1 he (hf.2.trans hv.symm)⟩

/-- For a nonempty circuit its vertex list, with the starting
occurrence removed, counts every arrival once. -/
theorem Circuit.passage_indegree [Fintype A] (C : G.Circuit) (v : V) :
    (C.passages.map (fun p => if G.head p.1 = v then (1 : ℕ) else 0)).sum =
      G.indegree C.counts v := by
  classical
  let w (a : A) := if G.head a = v then (1 : ℕ) else 0
  have hm : C.passages.map (fun p => w p.1) =
      (C.passages.map Prod.fst).map w := by simp [List.map_map, Function.comp_def]
  change (C.passages.map (fun p => w p.1)).sum = _
  rw [hm, C.passages_in, C.2.sum_weights]
  unfold indegree Circuit.counts
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.head a = v <;> simp [h, w]


theorem Walk.multisetCost_eq_arc_sum [Fintype A] {u v : V} {G : Network V A} (P : G.Walk u v) (c : A → ℝ) :
    multisetCost c P.counts = (P.arcs.map c).sum := by
  induction P with
  | nil => simp [multisetCost, cost, Walk.counts, Walk.arcs]
  | cons a P ih =>
    have hcount : (Walk.cons a P).counts = (fun e => if e = a then 1 else 0) + P.counts := by
      funext e
      by_cases he : e = a
      · subst e
        simp [Walk.counts, Walk.arcs, add_comm]
      · simp [Walk.counts, Walk.arcs, he, Ne.symm he]
    rw [hcount, multisetCost_add, ih]
    simp [multisetCost, cost, Walk.arcs]

section Restoration

variable {Q E : Type} {K : Network Q E}
variable (src dst : E → V)
variable (edge : ∀ e, G.Walk (src e) (dst e))
variable (route : ∀ e f, K.head e = K.tail f → G.Walk (dst e) (src f))

noncomputable def passageRouteArcs (p : E × E) : List A :=
  if h : K.head p.1 = K.tail p.2 then (route p.1 p.2 h).arcs else []

private def restoreAfter (first prev : E) {u v : Q} (P : K.Walk u v)
    (hfirst : v = K.tail first) (hprev : K.head prev = u) : G.Walk (dst prev) (src first) :=
  match P with
  | .nil _ => route prev first (hprev.trans hfirst)
  | .cons a P =>
    (route prev a hprev).append ((edge a).append
      (restoreAfter first a P hfirst rfl))

private theorem restoreAfter_arcs (first prev : E) {u v : Q} (P : K.Walk u v)
    (hfirst : v = K.tail first) (hprev : K.head prev = u) :
    (restoreAfter src dst edge route first prev P hfirst hprev).arcs.Perm
      (P.arcs.flatMap (fun e => (edge e).arcs) ++
        (closePorts first prev P.arcs).flatMap (passageRouteArcs src dst route)) := by
  induction P generalizing prev with
  | nil => simp [restoreAfter, closePorts, Walk.arcs, passageRouteArcs, hprev.trans hfirst]
  | cons a P ih =>
    simp only [restoreAfter, Walk.arcs_append, Walk.arcs, List.flatMap_cons, closePorts,
      passageRouteArcs, dif_pos hprev]
    have hr := (ih a hfirst rfl).append_left ((edge a).arcs)
    refine (hr.append_left (route prev a hprev).arcs).trans ?_
    simp only [List.append_assoc]
    have hcomm := List.perm_append_comm
      (l₁ := (route prev a hprev).arcs)
      (l₂ := (edge a).arcs ++ P.arcs.flatMap (fun e => (edge e).arcs))
    simpa only [List.append_assoc] using
      hcomm.append_right ((closePorts first a P.arcs).flatMap (passageRouteArcs src dst route))

private theorem restoreAfter_contains (first prev : E) {u v : Q} (P : K.Walk u v)
    (hfirst : v = K.tail first) (hprev : K.head prev = u) :
    let R := restoreAfter src dst edge route first prev P hfirst hprev
    (∀ e ∈ P.arcs, (edge e).vertices ⊆ R.vertices) ∧
    (∀ p ∈ closePorts first prev P.arcs, ∀ h : K.head p.1 = K.tail p.2,
      (route p.1 p.2 h).vertices ⊆ R.vertices) := by
  induction P generalizing prev with
  | nil =>
    refine ⟨by simp [Walk.arcs], ?_⟩
    intro p hp h
    obtain rfl : p = (prev, first) := List.mem_singleton.mp hp
    exact Set.Subset.rfl
  | cons a P ih =>
    obtain ⟨ha, hp⟩ := ih a hfirst rfl
    simp only [restoreAfter, Walk.vertices_append]
    refine ⟨?_, ?_⟩
    · intro e he x hx
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ha e he hx))
    · intro p he h x hx
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hx
      · exact Or.inr (Or.inr (hp p he h hx))

/-- Expand the arcs and the intervening routes in their cyclic order. The
permutation identity accounts for every occurrence, including the closing
route back to the first entry port. -/
theorem restore_circuit_ports (C : K.Circuit) (hne : C.2.arcs ≠ []) :
    ∃ R : G.Circuit, R.2.arcs.Perm
      (C.2.arcs.flatMap (fun e => (edge e).arcs) ++
        C.passages.flatMap (passageRouteArcs src dst route)) ∧
      (∀ e ∈ C.2.arcs, (edge e).vertices ⊆ R.2.vertices) ∧
      (∀ p ∈ C.passages, ∀ h : K.head p.1 = K.tail p.2,
        (route p.1 p.2 h).vertices ⊆ R.2.vertices) := by
  obtain ⟨u, P⟩ := C
  generalize he : u = v at P
  cases P with
  | nil => exact (hne rfl).elim
  | cons a P =>
    let Q := restoreAfter src dst edge route a a P rfl rfl
    obtain ⟨hEdges, hPorts⟩ := restoreAfter_contains src dst edge route a a P rfl rfl
    refine ⟨⟨src a, (edge a).append Q⟩, ?_, ?_, ?_⟩
    · simpa only [Q, Circuit.passages, Walk.arcs, Walk.arcs_append, List.flatMap_cons,
        List.append_assoc] using (restoreAfter_arcs src dst edge route a a P rfl rfl).append_left (edge a).arcs
    · intro e he x hx
      rw [Walk.vertices_append]
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hx
      · exact Or.inr (hEdges e he hx)
    · intro p hp h x hx
      rw [Walk.vertices_append]
      exact Or.inr (hPorts p hp h hx)

/-- A lifted circuit contains each arc realization and every canonical passage
at its stored ports, with multiplicity. -/
theorem restore_circuit_counts (C : K.Circuit) (hne : C.2.arcs ≠ []) :
    ∃ R : G.Circuit,
      (∀ a, R.counts a =
        (C.2.arcs.map (fun e => (edge e).counts a)).sum +
        (C.passages.map (fun p => (passageRouteArcs src dst route p).count a)).sum) ∧
      (∀ e ∈ C.2.arcs, ∀ a, (edge e).counts a ≤ R.counts a) ∧
      (∀ p ∈ C.passages, ∀ (h : K.head p.1 = K.tail p.2) a,
        (route p.1 p.2 h).counts a ≤ R.counts a) := by
  classical
  obtain ⟨R, hR, -, -⟩ := restore_circuit_ports src dst edge route C hne
  have hcount (a : A) : R.counts a =
      (C.2.arcs.map (fun e => (edge e).counts a)).sum +
      (C.passages.map (fun p => (passageRouteArcs src dst route p).count a)).sum := by
    unfold Circuit.counts Walk.counts
    rw [hR.count_eq, List.count_append, List.count_flatMap, List.count_flatMap]
    rfl
  refine ⟨R, hcount, ?_, ?_⟩
  · intro e he a
    rw [hcount]
    have hm : (edge e).counts a ∈ C.2.arcs.map (fun f => (edge f).counts a) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    exact (List.le_sum_of_mem hm).trans (Nat.le_add_right ..)
  · intro p hp h a
    rw [hcount]
    have hm : (route p.1 p.2 h).counts a ∈
        C.passages.map (fun q => (passageRouteArcs src dst route q).count a) :=
      List.mem_map.mpr ⟨p, hp, by simp [passageRouteArcs, h, Walk.counts]⟩
    exact (List.le_sum_of_mem hm).trans (Nat.le_add_left ..)

/-- The price of a restored closed walk is the sum of the edge realizations
and the routes between successive ports, including the closing passage. -/
theorem restore_circuit_cost [Fintype A] (c : A → ℝ) (C : K.Circuit) (hne : C.2.arcs ≠ []) :
    ∃ R : G.Circuit, multisetCost c R.counts =
      (C.2.arcs.map (fun e => multisetCost c (edge e).counts)).sum +
        (C.passages.map (fun p => ((passageRouteArcs src dst route p).map c).sum)).sum ∧
      (∀ e ∈ C.2.arcs, (edge e).vertices ⊆ R.2.vertices) ∧
      (∀ p ∈ C.passages, ∀ h : K.head p.1 = K.tail p.2,
        (route p.1 p.2 h).vertices ⊆ R.2.vertices) ∧
      R.2.arcs.Perm (C.2.arcs.flatMap (fun e => (edge e).arcs) ++
        C.passages.flatMap (passageRouteArcs src dst route)) := by
  obtain ⟨R, hR, hE, hP⟩ := restore_circuit_ports src dst edge route C hne
  refine ⟨R, ?_, hE, hP, hR⟩
  have hsum {T : Type} (l : List T) (f : T → List A) :
      ((l.flatMap f).map c).sum = (l.map (fun e => ((f e).map c).sum)).sum := by
    induction l with
    | nil => rfl
    | cons e l ih => simp [ih]
  change multisetCost c R.2.counts = _
  rw [R.2.multisetCost_eq_arc_sum, (hR.map c).sum_eq, List.map_append, List.sum_append, hsum, hsum]
  simp only [Walk.multisetCost_eq_arc_sum]

end Restoration

end ATSP.Network
