import ATSP.CoverSplit

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A U E : Type} (G : Network V A) (K : Network U E)

/-- Replace each used auxiliary arc by its prescribed labelled walk.
At an auxiliary the vertex map uses its unique incoming port. The
replacement of the outgoing arc then inserts the repair before using
the original outgoing arc. -/
noncomputable def restoreWalk (port : U → V) (Y : E → ℕ)
    (route : ∀ e, 0 < Y e → G.Walk (port (K.tail e)) (port (K.head e))) :
    {u v : U} → (P : K.Walk u v) → (∀ e ∈ P.arcs, 0 < Y e) → G.Walk (port u) (port v)
  | _, _, .nil u, _ => .nil (port u)
  | _, _, .cons e P, h =>
    (route e (h e List.mem_cons_self)).append
      (restoreWalk port Y route P (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem restoreWalk_keeps_vertex (port : U → V) (Y : E → ℕ)
    (route : ∀ e, 0 < Y e → G.Walk (port (K.tail e)) (port (K.head e)))
    {u v : U} (P : K.Walk u v) (h : ∀ e ∈ P.arcs, 0 < Y e)
    {w : U} (hw : w ∈ P.vertices) :
    port w ∈ (G.restoreWalk K port Y route P h).vertices := by
  induction P with
  | nil =>
    have he : w = _ := hw
    subst w
    exact (G.restoreWalk K port Y route _ h).start_mem
  | cons e P ih =>
    rw [restoreWalk, Walk.vertices_append]
    rcases hw with he | hw
    · exact Or.inl (he ▸ (route e (h e List.mem_cons_self)).start_mem)
    · exact Or.inr (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) hw)

theorem restoreWalk_arcs (port : U → V) (Y : E → ℕ)
    (route : ∀ e, 0 < Y e → G.Walk (port (K.tail e)) (port (K.head e)))
    {u v : U} (P : K.Walk u v) (h : ∀ e ∈ P.arcs, 0 < Y e) :
    (G.restoreWalk K port Y route P h).arcs =
      P.arcs.flatMap (fun e => if he : 0 < Y e then (route e he).arcs else []) := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    rw [restoreWalk, Walk.arcs_append, ih]
    simp only [Walk.arcs, List.flatMap_cons, dif_pos (h e List.mem_cons_self)]

private theorem Walk.vertexList_append_suffix {G : Network V A} {u v w : V}
    (P : G.Walk u v) (Q : G.Walk v w) :
    Q.vertexList <:+ (P.append Q).vertexList := by
  induction P with
  | nil => exact ⟨[], rfl⟩
  | cons e P ih => exact (ih Q).trans (List.suffix_cons _ _)

/-- Each used arc has a nonempty replacement. Its starting vertex
and the following walk therefore occur in the restored vertex list
in the same order, including repeated visits. -/
theorem restoreWalk_vertexList (port : U → V) (Y : E → ℕ)
    (route : ∀ e, 0 < Y e → G.Walk (port (K.tail e)) (port (K.head e)))
    (hne : ∀ e (he : 0 < Y e), (route e he).arcs ≠ [])
    {u v : U} (P : K.Walk u v) (h : ∀ e ∈ P.arcs, 0 < Y e) :
    (P.vertexList.map port).Sublist (G.restoreWalk K port Y route P h).vertexList := by
  have hStart {u v w : V} (P : G.Walk u v) (Q : G.Walk v w) (hne : P.arcs ≠ []) :
      (u :: Q.vertexList).Sublist (P.append Q).vertexList := by
    cases P with
    | nil => exact (hne rfl).elim
    | cons e P => exact (P.vertexList_append_suffix Q).sublist.cons_cons (G.tail e)
  induction P with
  | nil => exact List.Sublist.refl _
  | cons e P ih =>
    rw [restoreWalk]
    exact ((ih (fun a ha => h a (List.mem_cons_of_mem _ ha))).cons_cons _).trans
      (hStart _ _ (hne e (h e List.mem_cons_self)))

private theorem count_cons_label {v : U} (e : E) (P : K.Walk (K.head e) v) (b : E) :
    (Walk.cons e P).counts b = (if b = e then 1 else 0) + P.counts b := by
  classical
  by_cases h : b = e
  · subst b
    simp [Walk.counts, Walk.arcs, Nat.add_comm]
  · simp [Walk.counts, Walk.arcs, h, Ne.symm h]

theorem restoreWalk_counts [Fintype E] (port : U → V) (Y : E → ℕ)
    (route : ∀ e, 0 < Y e → G.Walk (port (K.tail e)) (port (K.head e)))
    {u v : U} (P : K.Walk u v) (h : ∀ e ∈ P.arcs, 0 < Y e) (a : A) :
    (G.restoreWalk K port Y route P h).counts a =
      ∑ e, P.counts e * (if hp : 0 < Y e then (route e hp).counts a else 0) := by
  classical
  let weight (e : E) := if hp : 0 < Y e then (route e hp).counts a else 0
  change (G.restoreWalk K port Y route P h).counts a = ∑ e, P.counts e * weight e
  induction P with
  | nil => simp [restoreWalk, Walk.counts, Walk.arcs]
  | cons e P ih =>
    rw [restoreWalk, Walk.counts_append]
    simp only [Pi.add_apply, K.count_cons_label, add_mul, Finset.sum_add_distrib]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp [weight, h e List.mem_cons_self]
    · intro b _ hb
      simp [hb]
    · simp


section Circuit

variable [Fintype A] [Fintype E]

omit [Fintype A] in
/-- A replacement of every used arc restores the rounded circuit
decomposition and preserves the mapped vertices of each circuit. -/
theorem restoreCoverCircuits (port : U → V) (Y : E → ℕ)
    (route : ∀ e, 0 < Y e → G.Walk (port (K.tail e)) (port (K.head e)))
    (hne : ∀ e (he : 0 < Y e), (route e he).arcs ≠ [])
    (before : List K.Circuit) (hBefore : Y = (before.map Circuit.counts).sum) :
    ∃ after : List G.Circuit,
      List.Forall₂ (fun (P : K.Circuit) (Q : G.Circuit) =>
        Q.1 = port P.1 ∧ (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧
          (Q.2.arcs = P.2.arcs.flatMap (fun e => if he : 0 < Y e then (route e he).arcs else [])) ∧
          (P.2.vertexList.map port).Sublist Q.2.vertexList) before after ∧
      ∀ a, (after.map Circuit.counts).sum a =
        ∑ e, Y e * (if hp : 0 < Y e then (route e hp).counts a else 0) := by
  classical
  have hpos (P : K.Circuit) (hP : P ∈ before) (e : E) (he : e ∈ P.2.arcs) : 0 < Y e := by
    have hle : P.counts e ≤ (before.map Circuit.counts).sum e := by
      clear hBefore
      induction before with
      | nil => simp at hP
      | cons Q Cs ih =>
        rcases List.mem_cons.mp hP with rfl | hP
        · exact Nat.le_add_right ..
        · exact (ih hP).trans (Nat.le_add_left ..)
    exact ((P.2.counts_pos e).2 he).trans_le (hBefore.symm ▸ hle)
  suffices ∀ C : List K.Circuit, (∀ P ∈ C, ∀ e ∈ P.2.arcs, 0 < Y e) →
      ∃ D : List G.Circuit,
        List.Forall₂ (fun (P : K.Circuit) (Q : G.Circuit) =>
          Q.1 = port P.1 ∧ (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧
          (Q.2.arcs = P.2.arcs.flatMap (fun e => if he : 0 < Y e then (route e he).arcs else [])) ∧
          (P.2.vertexList.map port).Sublist Q.2.vertexList) C D ∧
        ∀ a, (D.map Circuit.counts).sum a =
          ∑ e, (C.map Circuit.counts).sum e * (if hp : 0 < Y e then (route e hp).counts a else 0) by
    obtain ⟨D, hD, hcount⟩ := this before hpos
    exact ⟨D, hD, fun a => (hcount a).trans (by conv_lhs => rw [← hBefore])⟩
  intro C hC
  induction C with
  | nil => exact ⟨[], .nil, fun a => by simp⟩
  | cons P Cs ih =>
    let p := G.restoreWalk K port Y route P.2 (hC P List.mem_cons_self)
    obtain ⟨D, hD, hcount⟩ := ih (fun Q hQ => hC Q (List.mem_cons_of_mem _ hQ))
    refine ⟨⟨port P.1, p⟩ :: D, .cons ⟨rfl, ?_, ?_, ?_⟩ hD, ?_⟩
    · intro v hv
      exact G.restoreWalk_keeps_vertex K port Y route P.2 (hC P List.mem_cons_self) hv
    · exact G.restoreWalk_arcs K port Y route P.2 (hC P List.mem_cons_self)
    · exact G.restoreWalk_vertexList K port Y route hne P.2 (hC P List.mem_cons_self)
    · intro a
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      change p.counts a + (D.map Circuit.counts).sum a = _
      rw [hcount, G.restoreWalk_counts K]
      rfl

end Circuit
end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A U E : Type} [Fintype A] [Fintype U] [Fintype E]
variable (G : Network V A) (K : Network U E)

theorem circulation_potential_cost (c : E → ℝ) (p : U → ℝ) (Y : E → ℕ)
    (hY : K.Balanced Y) :
    multisetCost (fun e => c e + p (K.tail e) - p (K.head e)) Y = multisetCost c Y := by
  classical
  have sum_endpoint (endpoint : E → U) :
      (∑ e, p (endpoint e) * (Y e : ℝ)) =
        ∑ u, p u * (∑ e, if endpoint e = u then (Y e : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (endpoint e)]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  have degree_cast (endpoint : E → U) (u : U) :
      (∑ e, if endpoint e = u then (Y e : ℝ) else 0) =
        (↑(∑ e, if endpoint e = u then Y e else 0) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ => by split <;> simp_all
  have eq : (∑ e, p (K.tail e) * (Y e : ℝ)) = ∑ e, p (K.head e) * (Y e : ℝ) := by
    rw [sum_endpoint, sum_endpoint]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h := congrArg (fun n : ℕ => (n : ℝ)) (hY u).symm
    rw [degree_cast, degree_cast]
    exact congrArg (p u * ·) h
  unfold multisetCost cost
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [eq, add_sub_cancel_right]

omit [Fintype U] in
/-- The cost of restoring each closed walk is the sum of the prices
of its arc replacements, with their actual integral multiplicities. -/
theorem restoreCoverCircuits_cost
    (port : U → V) (Y : E → ℕ)
    (route : ∀ e, 0 < Y e → G.Walk (port (K.tail e)) (port (K.head e)))
    (hne : ∀ e (he : 0 < Y e), (route e he).arcs ≠ [])
    (before : List K.Circuit) (hBefore : Y = (before.map Circuit.counts).sum)
    (c : A → ℝ) (price : E → ℝ)
    (hprice : ∀ e (he : 0 < Y e), multisetCost c (route e he).counts ≤ price e) :
    ∃ after : List G.Circuit,
      List.Forall₂ (fun (P : K.Circuit) (Q : G.Circuit) =>
        Q.1 = port P.1 ∧ (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧
          (Q.2.arcs = P.2.arcs.flatMap (fun e => if he : 0 < Y e then (route e he).arcs else [])) ∧
          (P.2.vertexList.map port).Sublist Q.2.vertexList) before after ∧
      (∀ a, (after.map Circuit.counts).sum a =
        ∑ e, Y e * (if hp : 0 < Y e then (route e hp).counts a else 0)) ∧
      multisetCost c (after.map Circuit.counts).sum ≤ multisetCost price Y := by
  classical
  obtain ⟨after, ha, hcount⟩ := G.restoreCoverCircuits K port Y route hne before hBefore
  refine ⟨after, ha, hcount, ?_⟩
  unfold multisetCost cost
  simp_rw [hcount, Nat.cast_sum, Finset.mul_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : 0 < Y e
  · simp only [dif_pos he]
    have h := mul_le_mul_of_nonneg_left (hprice e he) (show 0 ≤ (Y e : ℝ) by positivity)
    unfold multisetCost cost at h
    rw [Finset.mul_sum] at h
    simpa only [mul_left_comm, mul_comm (a := (Y e : ℝ)) (b := price e)] using h
  · have h := Nat.eq_zero_of_not_pos he
    simp [h]

end ATSP.Network
