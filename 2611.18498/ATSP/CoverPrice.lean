import ATSP.CoverPorts
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype A] (G : Network V A)

theorem Walk.cost_eq_sum {G : Network V A} {u v : V} (P : G.Walk u v) (c : A → ℝ) :
    multisetCost c P.counts = (P.arcs.map c).sum := by
  classical
  induction P with
  | nil => simp [Walk.arcs, Walk.counts, multisetCost, cost]
  | cons a P ih =>
    have h : (Walk.cons a P).counts = (fun e => if e = a then 1 else 0) + P.counts := by
      funext e
      by_cases he : e = a
      · subst e
        simp [Walk.counts, Walk.arcs, Nat.add_comm]
      · simp [Walk.counts, Walk.arcs, he, Ne.symm he]
    rw [h, multisetCost_add, ih]
    unfold multisetCost cost
    simp [Walk.arcs, eq_comm]

omit [Fintype A] in
private theorem sublist_cost (c : A → ℝ) {l L : List A} (h : l.Sublist L)
    (hn : ∀ a ∈ L, 0 ≤ c a) : (l.map c).sum ≤ (L.map c).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hn a List.mem_cons_self, ih (fun b hb => hn b (List.mem_cons_of_mem _ hb))]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add_right (ih fun b hb => hn b (List.mem_cons_of_mem _ hb)) _

/-- Price an entry by the cheapest supplied route from it to the hub
and an exit by the cheapest supplied route from the hub. Every pair
of used ports then has a simple repair paid for by those prices. -/
theorem cover_hub_prices {n : ℕ} {W : Set V} {w : V} (c : A → ℝ)
    (hn : ∀ a, G.tail a ∈ W → G.head a ∈ W → 0 ≤ c a)
    (entry exit : Fin n → V)
    (P : ∀ j, G.Walk (entry j) w) (Q : ∀ j, G.Walk w (exit j))
    (hp : ∀ j, (P j).vertices ⊆ W) (hq : ∀ j, (Q j).vertices ⊆ W) :
    ∃ p q : V → ℝ,
      (∀ j, p (entry j) ≤ multisetCost c (P j).counts ∧ q (exit j) ≤ multisetCost c (Q j).counts) ∧
      ∀ i j, ∃ R : G.Walk (entry i) (exit j),
        R.vertices ⊆ W ∧ R.vertexList.Nodup ∧
        multisetCost c R.counts ≤ p (entry i) + q (exit j) := by
  classical
  let price (port : Fin n → V) (cost : Fin n → ℝ) (v : V) :=
    if h : (Finset.univ.filter fun j => port j = v).Nonempty then
      (Finset.exists_min_image _ cost h).choose |> cost
    else 0
  have hprice (port : Fin n → V) (cost : Fin n → ℝ) (j : Fin n) :
      ∃ i, port i = port j ∧ cost i = price port cost (port j) ∧ cost i ≤ cost j := by
    have hm : j ∈ Finset.univ.filter (fun i => port i = port j) := by simp
    have hne : (Finset.univ.filter (fun i => port i = port j)).Nonempty := ⟨j, hm⟩
    let h := Finset.exists_min_image _ cost hne
    refine ⟨h.choose, (Finset.mem_filter.mp h.choose_spec.1).2, ?_, h.choose_spec.2 j hm⟩
    simp [price, hne]
  let p := price entry (fun j => multisetCost c (P j).counts)
  let q := price exit (fun j => multisetCost c (Q j).counts)
  refine ⟨p, q, ?_, ?_⟩
  · intro j
    obtain ⟨i, -, he, hi⟩ := hprice entry (fun j => multisetCost c (P j).counts) j
    obtain ⟨k, -, he', hk⟩ := hprice exit (fun j => multisetCost c (Q j).counts) j
    exact ⟨he.symm.le.trans hi, he'.symm.le.trans hk⟩
  · intro i j
    obtain ⟨u, hu, he, -⟩ := hprice entry (fun j => multisetCost c (P j).counts) i
    obtain ⟨v, hv, he', -⟩ := hprice exit (fun j => multisetCost c (Q j).counts) j
    let full := (P u).append (Q v)
    have hFull : full.vertices ⊆ W := by
      change ((P u).append (Q v)).vertices ⊆ W
      rw [Walk.vertices_append]
      exact Set.union_subset (hp u) (hq v)
    obtain ⟨R, hR, hsub⟩ := full.simple_sublist
    have hin : R.vertices ⊆ W := R.vertices_subset (hq v (Q v).end_mem)
      (fun a ha => hFull (full.endpoints_mem (hsub.subset ha)).1)
    have hc : multisetCost c R.counts ≤ p (entry i) + q (exit j) := calc
      _ ≤ multisetCost c full.counts := by
        rw [R.cost_eq_sum, full.cost_eq_sum]
        exact sublist_cost c hsub (fun a ha => hn a (hFull (full.endpoints_mem ha).1)
          (hFull (full.endpoints_mem ha).2))
      _ = multisetCost c (P u).counts + multisetCost c (Q v).counts := by
        change multisetCost c ((P u).append (Q v)).counts = _
        rw [Walk.counts_append, multisetCost_add]
      _ = _ := congrArg₂ (· + ·) he he'
    have transport {a b a' b' : V} (P : G.Walk a b) (ha : a = a') (hb : b = b')
        (hin : P.vertices ⊆ W) (hs : P.vertexList.Nodup) {bound : ℝ}
        (hc : multisetCost c P.counts ≤ bound) :
        ∃ Q : G.Walk a' b', Q.vertices ⊆ W ∧ Q.vertexList.Nodup ∧ multisetCost c Q.counts ≤ bound := by
      subst a'
      subst b'
      exact ⟨P, hin, hs, hc⟩
    exact transport R hu hv hin hR hc

end ATSP.Network

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

omit [Fintype V] [Fintype A] in
/-- Project a split walk by suppressing its switches. -/
def projectCoverWalk : {u v : V × Bool} → G.coverSplit.Walk u v → G.Walk u.1 v.1
  | _, _, .nil u => .nil u.1
  | _, _, .cons (.inl (a, _)) P => .cons a (projectCoverWalk P)
  | _, _, .cons (.inr (w, b)) P => projectCoverWalk (u := (w, !b)) P

omit [Fintype V] [Fintype A] in
theorem projectCoverWalk_inside {u v : V × Bool} (P : G.coverSplit.Walk u v) {W : Set V}
    (h : P.vertices ⊆ Prod.fst ⁻¹' W) : (G.projectCoverWalk P).vertices ⊆ W := by
  induction P with
  | nil u =>
    have hu : u.1 ∈ W := h (show u ∈ ({u} : Set (V × Bool)) from rfl)
    exact Set.singleton_subset_iff.mpr hu
  | cons e P ih =>
    rcases e with ⟨a, b⟩ | ⟨v, b⟩
    · have ha : G.tail a ∈ W := h (Or.inl rfl)
      exact Set.insert_subset_iff.mpr ⟨ha, ih (fun _ hz => h (Or.inr hz))⟩
    · exact ih (fun _ hz => h (Or.inr hz))

theorem projectCoverWalk_cost (c : A → ℝ) {u v : V × Bool} (P : G.coverSplit.Walk u v) :
    multisetCost c (G.projectCoverWalk P).counts =
      multisetCost (coverSplitCost c) P.counts := by
  simp only [Walk.cost_eq_sum]
  induction P with
  | nil => rfl
  | cons e P ih =>
    rcases e with ⟨a, b⟩ | ⟨v, b⟩
    · simp only [projectCoverWalk, Walk.arcs, List.map_cons, List.sum_cons, coverSplitCost]
      exact congrArg (c a + ·) ih
    · simp only [projectCoverWalk, Walk.arcs, List.map_cons, List.sum_cons, coverSplitCost, zero_add]
      exact ih

omit [Fintype V] [Fintype A] in
theorem Walk.split_at_vertex {X E : Type} {K : Network X E} {u v w : X}
    (P : K.Walk u v) (h : w ∈ P.vertices) :
    ∃ (pre : K.Walk u w) (post : K.Walk w v), P.arcs = pre.arcs ++ post.arcs ∧
      pre.vertices ⊆ P.vertices ∧ post.vertices ⊆ P.vertices := by
  induction P with
  | nil u =>
    have he : w = u := h
    subst w
    exact ⟨.nil u, .nil u, rfl, Set.Subset.rfl, Set.Subset.rfl⟩
  | cons e P ih =>
    rcases h with h | h
    · change w = K.tail e at h
      subst w
      exact ⟨.nil _, .cons e P, rfl, Set.singleton_subset_iff.mpr (Or.inl rfl), Set.Subset.rfl⟩
    · obtain ⟨pre, post, harcs, hp, hq⟩ := ih h
      exact ⟨.cons e pre, post, by simp [Walk.arcs, harcs], Set.insert_subset_insert hp,
        hq.trans (Set.subset_insert _ _)⟩

/-- The actual walks used for rerouting pay for all port pairs, using
only the removed base flow and the internal detour circulation. A
zero detour recovers the small-cut case. -/
theorem cover_crossing_prices
    (c : A → ℝ) {W : Set V} {hub : V}
    (hcost : ∀ a, G.tail a ∈ W → G.head a ∈ W → 0 ≤ c a)
    (F : G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W))
    (mid : Fin F.scale → V × Bool)
    (toHub : ∀ j, G.Walk (mid j).1 hub) (fromHub : ∀ j, G.Walk hub (mid j).1)
    (hm : ∀ j, mid j ∈ (F.routes j).inner.vertices)
    (ht : ∀ j, (toHub j).vertices ⊆ W) (hf : ∀ j, (fromHub j).vertices ⊆ W)
    (k : A → ℚ) (hk : ∀ a, 0 < k a → G.tail a ∈ W ∧ G.head a ∈ W)
    (huse : ∀ a, (∑ j, (((toHub j).counts a : ℚ) + ((fromHub j).counts a : ℚ))) /
      (2 * (F.scale : ℚ)) ≤ k a) :
    let entry (j : Fin F.scale) := (G.coverSplit.head (F.routes j).entry).1
    let exit (j : Fin F.scale) := (G.coverSplit.tail (F.routes j).exit).1
    ∃ p q : V → ℝ,
      (∑ j, (p (entry j) + q (exit j))) / (2 * (F.scale : ℝ)) ≤
        cost (coverSplitCost c) (fun e => (F.removed e : ℝ)) + cost c (fun a => (k a : ℝ)) ∧
      ∀ i j, ∃ R : G.Walk (entry i) (exit j),
        R.vertices ⊆ W ∧ R.vertexList.Nodup ∧
        multisetCost c R.counts ≤ p (entry i) + q (exit j) := by
  let entry (j : Fin F.scale) := (G.coverSplit.head (F.routes j).entry).1
  let exit (j : Fin F.scale) := (G.coverSplit.tail (F.routes j).exit).1
  choose pre post hsplit hpre hpost using fun j => (F.routes j).inner.split_at_vertex (hm j)
  let P (j : Fin F.scale) : G.Walk (entry j) hub :=
    (G.projectCoverWalk (pre j)).append (toHub j)
  let Q (j : Fin F.scale) : G.Walk hub (exit j) :=
    (fromHub j).append (G.projectCoverWalk (post j))
  have hP (j) : (P j).vertices ⊆ W := by
    unfold P
    rw [Walk.vertices_append]
    exact Set.union_subset (G.projectCoverWalk_inside _ ((hpre j).trans (F.routes j).inside)) (ht j)
  have hQ (j) : (Q j).vertices ⊆ W := by
    unfold Q
    rw [Walk.vertices_append]
    exact Set.union_subset (hf j) (G.projectCoverWalk_inside _ ((hpost j).trans (F.routes j).inside))
  obtain ⟨p, q, hle, hRepair⟩ := G.cover_hub_prices c hcost entry exit P Q hP hQ
  refine ⟨p, q, ?_, hRepair⟩
  have hden : (0 : ℝ) < 2 * (F.scale : ℝ) := by
    have := F.positive
    positivity
  have hcostEq (j : Fin F.scale) :
      multisetCost c (P j).counts + multisetCost c (Q j).counts =
        multisetCost (coverSplitCost c) (F.routes j).inner.counts +
          (multisetCost c (toHub j).counts + multisetCost c (fromHub j).counts) := by
    unfold P Q
    rw [Walk.counts_append, Walk.counts_append, multisetCost_add, multisetCost_add,
      G.projectCoverWalk_cost, G.projectCoverWalk_cost]
    have he : multisetCost (coverSplitCost c) (F.routes j).inner.counts =
        multisetCost (coverSplitCost c) (pre j).counts + multisetCost (coverSplitCost c) (post j).counts := by
      simp only [Walk.cost_eq_sum, hsplit j, List.map_append, List.sum_append]
    rw [he]
    ring
  have hSum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => add_le_add (hle j).1 (hle j).2)
  simp_rw [hcostEq, Finset.sum_add_distrib] at hSum
  have hBase :
      (∑ j, multisetCost (coverSplitCost c) (F.routes j).inner.counts) / (2 * (F.scale : ℝ)) =
        cost (coverSplitCost c) (fun e => (F.removed e : ℝ)) := by
    unfold multisetCost cost CoverPathFamily.removed CoverCrossing.removed
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only
    rw [show (↑((∑ i, ((F.routes i).inner.counts e : ℚ)) / (2 * (F.scale : ℚ))) : ℝ) =
        (∑ i, ((F.routes i).inner.counts e : ℝ)) / (2 * (F.scale : ℝ)) by
      simp only [← Rat.coe_castHom, map_div₀, map_mul, map_ofNat, map_natCast, map_sum]]
    rw [← Finset.mul_sum, mul_div_assoc]
  have hDetour :
      (∑ j, (multisetCost c (toHub j).counts + multisetCost c (fromHub j).counts)) /
        (2 * (F.scale : ℝ)) ≤ cost c (fun a => (k a : ℝ)) := by
    unfold multisetCost cost
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    have h : (∑ j, (((toHub j).counts a : ℝ) + ((fromHub j).counts a : ℝ))) /
        (2 * (F.scale : ℝ)) ≤ (k a : ℝ) := by
      have hh := Rat.cast_le (K := ℝ).mpr (huse a)
      simpa only [← Rat.coe_castHom, map_div₀, map_mul, map_ofNat, map_natCast, map_sum, map_add] using hh
    by_cases hp : 0 < k a
    · exact mul_le_mul_of_nonneg_left h (hcost a (hk a hp).1 (hk a hp).2)
    · have hz : 0 ≤ (∑ j, (((toHub j).counts a : ℝ) + ((fromHub j).counts a : ℝ))) /
          (2 * (F.scale : ℝ)) := by positivity
      have hkn : (k a : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
      rw [le_antisymm h (hkn.trans hz)]
  calc
    _ ≤ ((∑ j, multisetCost (coverSplitCost c) (F.routes j).inner.counts) +
        ∑ j, (multisetCost c (toHub j).counts + multisetCost c (fromHub j).counts)) /
        (2 * (F.scale : ℝ)) := by
      apply (div_le_div_iff_of_pos_right hden).2
      rw [Finset.sum_add_distrib]
      simpa only [Finset.sum_add_distrib] using hSum
    _ ≤ _ := by rw [add_div, hBase]; exact add_le_add_right hDetour _

end ATSP.Network
