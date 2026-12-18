import ATSP.CoverSupport
import ATSP.Components

open scoped BigOperators
open Classical

namespace ATSP.Network

theorem Walk.sum_weights {V A : Type} [Fintype A] {G : Network V A}
    {u v : V} (P : G.Walk u v) (w : A → ℕ) :
    (P.arcs.map w).sum = ∑ a, P.counts a * w a := by
  classical
  induction P with
  | nil => simp [Walk.arcs, Walk.counts]
  | cons a P ih =>
    have h (e : A) : (Walk.cons a P).counts e =
        (if e = a then 1 else 0) + P.counts e := by
      by_cases he : e = a
      · subst e
        simp [Walk.arcs, Walk.counts, Nat.add_comm]
      · simp [Walk.arcs, Walk.counts, he, Ne.symm he]
    simp only [Walk.arcs, List.map_cons, List.sum_cons]
    rw [ih]
    simp_rw [h, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro e _ he
      simp [he]
    · simp

theorem sum_circuit_weights {V A : Type} [Fintype A] {G : Network V A}
    (C : List G.Circuit) (w : A → ℕ) :
    (C.map fun P => (P.2.arcs.map w).sum).sum =
      ∑ a, (C.map Circuit.counts).sum a * w a := by
  induction C with
  | nil => simp
  | cons P Cs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [P.2.sum_weights w, ih]
    rfl

theorem Walk.vertexList_eq_heads {V A : Type} {G : Network V A}
    {u v : V} (P : G.Walk u v) : P.vertexList = u :: P.arcs.map G.head := by
  induction P with
  | nil => rfl
  | cons a P ih => simp [Walk.vertexList, Walk.arcs, ih]

private theorem Walk.visit_bound {V A : Type} {G : Network V A}
    {u v : V} (P : G.Walk u v) (w : V) {W : Set V}
    (hs : P.vertexList.Nodup) (hi : P.vertices ⊆ W) :
    (if u = w then 1 else 0) + (P.arcs.map (fun a => if G.head a = w then 1 else 0)).sum ≤
      if w ∈ W then 1 else 0 := by
  classical
  have he (L : List V) : (L.map (fun z => if z = w then (1 : ℕ) else 0)).sum = L.count w := by
    induction L with
    | nil => rfl
    | cons z L ih =>
      rw [List.map_cons, List.sum_cons, List.count_cons, ih]
      by_cases h : z = w <;> simp [h, Nat.add_comm]
  have hcount : (if u = w then 1 else 0) +
      (P.arcs.map (fun a => if G.head a = w then 1 else 0)).sum = P.vertexList.count w := by
    have h := he P.vertexList
    rw [P.vertexList_eq_heads] at h ⊢
    simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using h
  rw [hcount]
  by_cases hw : w ∈ W
  · rw [if_pos hw]
    exact List.nodup_iff_count.mp hs w
  · rw [if_neg hw, List.count_eq_zero.mpr (fun h => hw (hi ((P.mem_vertexList w).1 h)))]

section Repair

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I] (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)
local notation "E" => (L × Bool × Bool) ⊕ I

noncomputable def coverArrival (v : V) : L → ℕ
  | .inl (a, _) => if G.head a = v then 1 else 0
  | .inr _ => 0

theorem coverProjection_indegree_sum (F : L → ℕ) (v : V) :
    G.indegree (coverProjection F) v = ∑ e, F e * G.coverArrival v e := by
  classical
  unfold indegree
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [coverArrival, Fintype.sum_bool, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : G.head a = v <;> simp [coverProjection, ha, add_comm]

/-- Original-arc arrivals that still end at an old copy. This sum
excludes switches and is therefore bounded by its ordinary gate. -/
noncomputable def oldCoverArrivals (W : I → Set V) (Y : E → ℕ) (v : V) (b : Bool) : ℕ :=
  let R := G.coverSplit.coverRerouted (coverOwner W)
  ∑ e : E, Y e * (match e with
    | .inl (.inl _, _, _) => if R.head e = .inl (v, b) then 1 else 0
    | _ => 0)

theorem oldCoverArrivals_le (W : I → Set V) (Y : E → ℕ) (v : V) (b : Bool) :
    G.oldCoverArrivals W Y v b ≤ (G.coverSplit.coverRerouted (coverOwner W)).indegree Y (.inl (v, b)) := by
  classical
  unfold oldCoverArrivals indegree
  refine Finset.sum_le_sum fun e _ => ?_
  rcases e with ⟨e, t, h⟩ | i
  · rcases e with a | s
    · by_cases he : (G.coverSplit.coverRerouted (coverOwner W)).head (.inl (.inl a, t, h)) = .inl (v, b)
      · simp [he]
      · simp [he]
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Each recovered path adds at most one arrival at a designated
vertex. The original entering arc is charged as the path's first
visit, and does not contribute to the old copy's degree. -/
theorem repaired_indegree_le
    (W : I → Set V) (Y : E → ℕ)
    (before : List (G.coverSplit.coverRerouted (coverOwner W)).Circuit)
    (after : List G.coverSplit.Circuit)
    (hBefore : Y = (before.map Circuit.counts).sum)
    (trace : G.CoverRepairTrace W Y before after) (v : V) :
    G.indegree (coverProjection (after.map Circuit.counts).sum) v ≤
      G.oldCoverArrivals W Y v false + G.oldCoverArrivals W Y v true +
        ∑ i, (if v ∈ W i then 1 else 0) := by
  classical
  let R := G.coverSplit.coverRerouted (coverOwner W)
  let labels (e : E) := if 0 < Y e then G.coverRepairLabels (coverOwner W) trace.entry trace.exit trace.repair e else []
  let w (e : E) := ((labels e).map (G.coverArrival v)).sum
  let old (b : Bool) (e : E) : ℕ := match e with
    | .inl (.inl _, _, _) => if R.head e = .inl (v, b) then 1 else 0
    | _ => 0
  let first (i : I) : ℕ := if (G.coverSplit.head (trace.entry i).1).1 = v then 1 else 0
  let rest (i : I) := ((trace.repair i).arcs.map (fun a => if G.head a = v then (1 : ℕ) else 0)).sum
  let enter (e : E) := ∑ i, if e = .inl (trace.entry i) then first i else 0
  let leave (e : E) := ∑ i, if e = .inl (trace.exit i) then rest i else 0
  have listWeight (l : List E) : ((l.flatMap labels).map (G.coverArrival v)).sum = (l.map w).sum := by
    induction l with
    | nil => rfl
    | cons e l ih => simp [labels, w, List.flatMap_cons, ih, List.sum_append]
  have eq : G.indegree (coverProjection (after.map Circuit.counts).sum) v = ∑ e, Y e * w e := by
    rw [G.coverProjection_indegree_sum, ← sum_circuit_weights]
    have h {C : List R.Circuit} {D : List G.coverSplit.Circuit}
        (hRel : List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
          Q.2.arcs = P.2.arcs.flatMap labels) C D) :
        (D.map fun P => (P.2.arcs.map (G.coverArrival v)).sum).sum =
          (C.map fun P => (P.2.arcs.map w).sum).sum := by
      induction hRel with
      | nil => rfl
      | cons he _ ih =>
        simp only [List.map_cons, List.sum_cons, he, listWeight, ih]
    rw [h trace.labels, sum_circuit_weights, ← hBefore]
  have bound (e : E) (he : 0 < Y e) : w e ≤ old false e + old true e + enter e + leave e := by
    rcases e with ⟨e, t, b⟩ | i
    · have hIn : G.coverArrival v e ≤ old false (.inl (e, t, b)) +
          old true (.inl (e, t, b)) + enter (.inl (e, t, b)) := by
        rcases e with ⟨a, d⟩ | ⟨u, d⟩
        · cases h : R.head (.inl (.inl (a, d), t, b)) with
          | inl u =>
            have he : G.coverSplit.head (.inl (a, d)) = u := reroutedEndpoint_old h
            subst u
            cases d <;> by_cases hv : G.head a = v <;> simp [coverArrival, old, h, coverSplit, hv]
          | inr ib =>
            obtain ⟨i, d'⟩ := ib
            have heq := (trace.entryPort i).2.1 _ ⟨he, d', h⟩
            have hi : first i = G.coverArrival v (.inl (a, d)) := by
              unfold first
              rw [← heq]
              rfl
            have hle : first i ≤ enter (.inl (.inl (a, d), t, b)) := by
              unfold enter
              apply le_trans _ (Finset.single_le_sum (f := fun j =>
                if (.inl (.inl (a, d), t, b) : E) = .inl (trace.entry j) then first j else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
              simp [heq]
            omega
        · exact Nat.zero_le _
      have hW : w (.inl (e, t, b)) ≤ G.coverArrival v e + leave (.inl (e, t, b)) := by
        cases h : R.tail (.inl (e, t, b)) with
        | inl u =>
          change reroutedEndpoint (coverOwner W) (G.coverSplit.tail e) t = .inl u at h
          simp [w, labels, he, coverRepairLabels, h]
        | inr ib =>
          obtain ⟨i, d⟩ := ib
          have heq := (trace.exitPort i).2.1 _ ⟨he, d, h⟩
          have hle : rest i ≤ leave (.inl (e, t, b)) := by
            unfold leave
            apply le_trans _ (Finset.single_le_sum (f := fun j =>
              if (.inl (e, t, b) : E) = .inl (trace.exit j) then rest j else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
            simp [heq]
          change reroutedEndpoint (coverOwner W) (G.coverSplit.tail e) t = .inr (i, d) at h
          have hw : w (.inl (e, t, b)) = rest i + G.coverArrival v e := by
            simp [w, labels, he, coverRepairLabels, h, List.sum_append, List.map_map,
              Function.comp_def, coverArrival, rest]
          omega
      omega
    · simp [w, labels, he, coverRepairLabels, coverArrival]
  rw [eq]
  calc
    _ ≤ ∑ e, Y e * (old false e + old true e + enter e + leave e) := by
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases he : 0 < Y e
      · exact Nat.mul_le_mul_left _ (bound e he)
      · simp [Nat.eq_zero_of_not_pos he]
    _ = G.oldCoverArrivals W Y v false + G.oldCoverArrivals W Y v true +
          (∑ i, first i) + ∑ i, rest i := by
      simp only [Nat.mul_add, Finset.sum_add_distrib, oldCoverArrivals, old]
      congr 1
      · congr 1
        unfold enter
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (.inl (trace.entry i))]
        · simp [(trace.entryPort i).2.2]
        · intro e _ he
          simp [he]
        · simp
      · unfold leave
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (.inl (trace.exit i))]
        · simp [(trace.exitPort i).2.2]
        · intro e _ he
          simp [he]
        · simp
    _ ≤ _ := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum fun i _ => (trace.repair i).visit_bound v (trace.simple i) (trace.inside i)

end Repair
end ATSP.Network

namespace ATSP.Network

theorem coverSplit_weakReach_project {V A : Type} (G : Network V A)
    {Y : (A × Bool) ⊕ (V × Bool) → ℕ} {u v : V × Bool}
    (h : G.coverSplit.weakReach Y u v) :
    G.weakReach (coverProjection Y) u.1 v.1 := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e, hp, he⟩ := he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rcases e with ⟨a, b⟩ | ⟨v, b⟩
      · apply ih.trans (Relation.ReflTransGen.single ?_)
        refine ⟨a, ?_, by first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩⟩
        cases b <;> simp only [coverProjection] at * <;> omega
      · exact ih

theorem coverRestored_vertices_connected {V A : Type} (G : Network V A)
    {C : List G.coverSplit.Circuit} {P : G.coverSplit.Circuit} (hp : P ∈ C)
    {u v : V × Bool} (hu : u ∈ P.2.vertices) (hv : v ∈ P.2.vertices) :
    G.weakReach (coverProjection (C.map Circuit.counts).sum) u.1 v.1 := by
  have hCount (e) := circuit_count_le hp e
  have h₁ := G.coverSplit_weakReach_project (P.2.weakReach_of_counts_le hCount hu)
  have h₂ := G.coverSplit_weakReach_project (P.2.weakReach_of_counts_le hCount hv)
  exact (G.weakReach_symm h₁).trans h₂

end ATSP.Network
