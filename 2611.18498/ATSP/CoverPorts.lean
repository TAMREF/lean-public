import ATSP.CoverRoutes
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {U E : Type} (K : Network U E)

private theorem root_eq_some {R : Set U} {v w : U} (h : regionRoot R v = some w) :
    v = w ∧ v ∈ R := by
  unfold regionRoot at h
  split at h
  · exact ⟨Option.some.inj h, by assumption⟩
  · cases h

private theorem root_eq_none {R : Set U} {v : U} (h : regionRoot R v = none) :
    v ∉ R := by
  intro hv
  simp [regionRoot, hv] at h

/-- Lift a walk that stays away from the contracted root. All of its
arc labels and the two ports are recovered. -/
private theorem unroot_inner {R : Set U} {u v : Option U} (P : (K.rootedRegion R).Walk u v)
    (hno : none ∉ P.vertices) (hv : ∃ b ∈ R, v = some b) :
    ∃ (a b : U) (Q : K.Walk a b),
      u = some a ∧ v = some b ∧ Q.arcs = P.arcs ∧ Q.vertices ⊆ R := by
  induction P with
  | nil u =>
    obtain ⟨b, hb, he⟩ := hv
    exact ⟨b, b, .nil b, he, he, rfl, Set.singleton_subset_iff.mpr hb⟩
  | cons e P ih =>
    have htail : K.tail e ∈ R := by
      by_contra hn
      have he : (K.rootedRegion R).tail e = none := by
        change regionRoot R (K.tail e) = none
        simp [regionRoot, hn]
      exact hno (Or.inl he.symm)
    obtain ⟨a, b, Q, he, hEnd, hArc, hin⟩ := ih (fun h => hno (Or.inr h)) hv
    have he' : regionRoot R (K.head e) = some a := he
    have hhead : K.head e = a := (root_eq_some he').1
    subst a
    refine ⟨K.tail e, b, .cons e Q, ?_, hEnd, ?_, ?_⟩
    · change regionRoot R (K.tail e) = some (K.tail e)
      simp [regionRoot, htail]
    · simp [Walk.arcs, hArc]
    · exact Set.insert_subset_iff.mpr ⟨htail, hin⟩

private theorem walk_nil_eq {G : Network U E} {u v : U} (P : G.Walk u v) (h : P.arcs = []) :
    u = v ∧ P.vertexList = [u] := by
  cases P with
  | nil => exact ⟨rfl, rfl⟩
  | cons => cases h

theorem Walk.snoc_decompose {G : Network U E} {u v : U}
    (P : G.Walk u v) (hn : P.arcs ≠ []) :
    ∃ (e : E) (pre : G.Walk u (G.tail e)), G.head e = v ∧
      P.arcs = pre.arcs ++ [e] ∧ P.vertexList = pre.vertexList ++ [v] := by
  induction P with
  | nil => exact (hn rfl).elim
  | cons a P ih =>
    by_cases h : P.arcs = []
    · obtain ⟨he, hv⟩ := walk_nil_eq P h
      exact ⟨a, .nil _, he, by simp [Walk.arcs, h], by simp [Walk.vertexList, hv, he]⟩
    · obtain ⟨e, pre, he, ha, hv⟩ := ih h
      exact ⟨e, .cons a pre, he, by simp [Walk.arcs, ha], by simp [Walk.vertexList, hv]⟩

private theorem first_rooted {R : Set U} {w : U} (hw : w ∈ R)
    (P : (K.rootedRegion R).Walk none (some w)) (hs : P.vertexList.Nodup) :
    ∃ (e : E) (pre : K.Walk (K.head e) w), K.enters R e ∧
      pre.vertices ⊆ R ∧ P.arcs = e :: pre.arcs := by
  generalize he : (none : Option U) = root at P
  generalize hw' : (some w : Option U) = target at P
  cases P with
  | nil => rw [← he] at hw'; cases hw'
  | cons e P =>
    have htail : (K.rootedRegion R).tail e = none := he.symm
    have hP : none ∉ P.vertices := by
      intro hn
      have hcons := List.nodup_cons.mp hs
      exact hcons.1 ((P.mem_vertexList _).2 (htail ▸ hn))
    obtain ⟨a, b, pre, ha, hb, harcs, hin⟩ :=
      K.unroot_inner P hP ⟨w, hw, hw'.symm⟩
    have ha' : regionRoot R (K.head e) = some a := ha
    have hb' : b = w := Option.some.inj (hb.symm.trans hw'.symm)
    obtain ⟨heq, hm⟩ := root_eq_some ha'
    subst a
    subst b
    exact ⟨e, pre, ⟨root_eq_none htail, hm⟩, hin, by simp [Walk.arcs, harcs]⟩

private theorem last_rooted {R : Set U} {w : U}
    (P : (K.rootedRegion R).Walk (some w) none) (hs : P.vertexList.Nodup) :
    ∃ (e : E) (post : K.Walk w (K.tail e)), K.enters Rᶜ e ∧
      post.vertices ⊆ R ∧ P.arcs = post.arcs ++ [e] := by
  have hn : P.arcs ≠ [] := by
    intro he
    generalize hs' : (some w : Option U) = source at P
    generalize ht' : (none : Option U) = target at P
    cases P with
    | nil => rw [← hs'] at ht'; cases ht'
    | cons => cases he
  obtain ⟨e, pre, hEnd, harcs, hver⟩ := P.snoc_decompose hn
  have hpre : none ∉ pre.vertices := by
    intro hh
    rw [hver] at hs
    exact (List.nodup_append.mp hs).2.2 none ((pre.mem_vertexList _).2 hh)
      none (by simp) rfl
  have htail : (K.rootedRegion R).tail e ≠ none := by
    intro he
    exact hpre (he ▸ pre.end_mem)
  have ht : K.tail e ∈ R := by
    by_contra h
    apply htail
    change regionRoot R (K.tail e) = none
    simp [regionRoot, h]
  have hte : (K.rootedRegion R).tail e = some (K.tail e) := by
    change regionRoot R (K.tail e) = some (K.tail e)
    simp [regionRoot, ht]
  obtain ⟨a, b, post, ha, hb, hArc, hin⟩ :=
    K.unroot_inner pre hpre ⟨K.tail e, ht, hte⟩
  have heA : a = w := Option.some.inj ha.symm
  have heB : b = K.tail e := Option.some.inj (hb.symm.trans hte)
  subst a
  subst b
  refine ⟨e, post, ⟨by simpa using ht, root_eq_none hEnd⟩, hin, ?_⟩
  rw [harcs, hArc]

/-- Turn paired root-to-hub and hub-to-root paths into the actual
labelled walks used by the rerouting. -/
theorem rooted_crossing {R : Set U} {w : U} (hw : w ∈ R)
    (P : (K.rootedRegion R).Walk none (some w))
    (Q : (K.rootedRegion R).Walk (some w) none)
    (hp : P.vertexList.Nodup) (hq : Q.vertexList.Nodup) :
    ∃ C : K.CoverCrossing R,
      (∀ e, C.removed e + C.incoming e + C.outgoing e = (P.counts e : ℚ) + (Q.counts e : ℚ)) ∧
      w ∈ C.inner.vertices ∧
      (∃ pre : K.Walk (K.head C.entry) w, pre.vertices ⊆ R ∧ P.arcs = C.entry :: pre.arcs) ∧
      ∃ post : K.Walk w (K.tail C.exit), post.vertices ⊆ R ∧ Q.arcs = post.arcs ++ [C.exit] := by
  obtain ⟨entry, pre, hentry, hpre, hP⟩ := K.first_rooted hw P hp
  obtain ⟨exit, post, hexit, hpost, hQ⟩ := K.last_rooted Q hq
  let C : K.CoverCrossing R := ⟨entry, exit, pre.append post, hentry, hexit,
    by rw [Walk.vertices_append]; exact Set.union_subset hpre hpost⟩
  refine ⟨C, ?_, ?_⟩
  · intro e
    classical
    unfold CoverCrossing.removed CoverCrossing.incoming CoverCrossing.outgoing
    simp only [C, Walk.counts, Walk.arcs_append, hP, hQ, List.count_cons,
      List.count_append, Nat.cast_add]
    have hE : (entry = e) ↔ e = entry := eq_comm
    have hX : (exit = e) ↔ e = exit := eq_comm
    simp only [List.count_nil, beq_iff_eq, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
      hE, hX]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · change w ∈ (pre.append post).vertices
      rw [Walk.vertices_append]
      exact Or.inl pre.end_mem
    · exact ⟨pre, hpre, hP⟩
    · exact ⟨post, hpost, hQ⟩

theorem pathUsage_eq_sum_get {s t : U} (Ps : List (K.Walk s t)) (e : E) :
    K.pathUsage Ps e = ∑ j : Fin Ps.length, (Ps.get j).counts e := by
  induction Ps with
  | nil => simp [pathUsage]
  | cons P Ps ih =>
    change P.counts e + K.pathUsage Ps e =
      ∑ j : Fin (Ps.length + 1), ((P :: Ps).get j).counts e
    rw [Fin.sum_univ_succ, ih]
    rfl

/-- Pair the equal-length lists through their shared hub and retain
the labelled walk and the original usage bound for every arc. -/
theorem rooted_half_family {R : Set U} {w : U} (hw : w ∈ R)
    (z : E → ℚ) (scale : ℕ) (hs : 0 < scale)
    (P : List ((K.rootedRegion R).Walk none (some w)))
    (Q : List ((K.rootedRegion R).Walk (some w) none))
    (hP : P.length = scale) (hQ : Q.length = scale)
    (hPs : ∀ p ∈ P, p.vertexList.Nodup) (hQs : ∀ q ∈ Q, q.vertexList.Nodup)
    (huse : ∀ e, ((K.rootedRegion R).pathUsage P e : ℚ) +
      ((K.rootedRegion R).pathUsage Q e : ℚ) ≤ (2 * (scale : ℚ)) * z e) :
    ∃ F : K.CoverPathFamily R,
      (∀ e, F.removed e + F.incoming e + F.outgoing e ≤ z e) ∧
      ∀ j, w ∈ (F.routes j).inner.vertices ∧
        (∃ p ∈ P, (F.routes j).entry ∈ p.arcs) ∧
        (∃ q ∈ Q, ∃ post : K.Walk w (K.tail (F.routes j).exit), post.vertices ⊆ R ∧
          q.arcs = post.arcs ++ [(F.routes j).exit]) := by
  let getP (j : Fin scale) := P.get (Fin.cast hP.symm j)
  let getQ (j : Fin scale) := Q.get (Fin.cast hQ.symm j)
  have hp (j : Fin scale) : getP j ∈ P := List.get_mem P _
  have hq (j : Fin scale) : getQ j ∈ Q := List.get_mem Q _
  choose route hcount hh using fun j : Fin scale =>
    K.rooted_crossing hw (getP j) (getQ j) (hPs _ (hp j)) (hQs _ (hq j))
  let F : K.CoverPathFamily R := ⟨scale, hs, route⟩
  have hEntry (j : Fin scale) : (route j).entry ∈ (getP j).arcs := by
    obtain ⟨pre, -, hpre⟩ := (hh j).2.1
    rw [hpre]
    exact List.mem_cons_self
  refine ⟨F, fun e => ?_, fun j => ⟨(hh j).1, ⟨getP j, hp j, hEntry j⟩,
    ⟨getQ j, hq j, (hh j).2.2⟩⟩⟩
  have hPsum : ∑ j, ((getP j).counts e : ℚ) = ((K.rootedRegion R).pathUsage P e : ℚ) := by
    rw [(K.rootedRegion R).pathUsage_eq_sum_get, Nat.cast_sum]
    exact (Fin.castOrderIso hP.symm).toEquiv.sum_comp (fun j => ((P.get j).counts e : ℚ))
  have hQsum : ∑ j, ((getQ j).counts e : ℚ) = ((K.rootedRegion R).pathUsage Q e : ℚ) := by
    rw [(K.rootedRegion R).pathUsage_eq_sum_get, Nat.cast_sum]
    exact (Fin.castOrderIso hQ.symm).toEquiv.sum_comp (fun j => ((Q.get j).counts e : ℚ))
  have hden : (0 : ℚ) < 2 * (scale : ℚ) := by positivity
  dsimp only [CoverPathFamily.removed, CoverPathFamily.incoming, CoverPathFamily.outgoing, F]
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [hcount]
  rw [Finset.sum_add_distrib, hPsum, hQsum, div_le_iff₀ hden, mul_comm (z e)]
  exact huse e


section SmallCut

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

omit [Fintype V] [Fintype A] in
theorem lower_walk_end {z : (A × Bool) ⊕ (V × Bool) → ℚ} {W : Set V}
    (hup : ∀ v ∈ W, z (.inr (v, false)) = 0) {u v : V × Bool}
    (P : G.coverSplit.Walk u v) (hstart : u.2 = false)
    (hinside : P.vertices ⊆ Prod.fst ⁻¹' W) (hpos : ∀ e ∈ P.arcs, 0 < z e) :
    v.2 = false := by
  induction P with
  | nil => exact hstart
  | cons e P ih =>
    apply ih _ (fun _ h => hinside (Or.inr h)) (fun a ha => hpos a (List.mem_cons_of_mem _ ha))
    rcases e with ⟨a, b⟩ | ⟨v, b⟩
    · exact hstart
    · change b = false at hstart
      subst b
      exact ((hup v (hinside (Or.inl rfl))).not_gt (hpos _ List.mem_cons_self)).elim

/-- The lower-hub packing supplies actual boundary arcs of the small
atom. No selected walk can exit through the upper layer. -/
theorem small_upper_crossings (maxflow : CoverMaxFlow)
    (z : (A × Bool) ⊕ (V × Bool) → ℚ) (hbal : G.coverSplit.Balanced z)
    (hpos : ∀ e, 0 ≤ z e)
    (W : Set V) (w : V) (hw : w ∈ W)
    (hup : ∀ v ∈ W, z (.inr (v, false)) = 0)
    (hcut : ∀ S : Set V, S.Nonempty → S ⊆ W →
      1 / 2 ≤ G.incoming (fun a => z (.inl (a, false))) S) :
    ∃ F : G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W),
      (∀ e, F.removed e + F.incoming e + F.outgoing e ≤ z e) ∧
      ∀ j, (w, false) ∈ (F.routes j).inner.vertices ∧
        (G.coverSplit.tail (F.routes j).exit).2 = false := by
  obtain ⟨scale, P, Q, hs, hp, hq, hpS, hqS, huse⟩ :=
    G.small_upper_half_paths maxflow z hbal hpos W w hw hcut
  obtain ⟨F, hF, h⟩ := G.coverSplit.rooted_half_family
    (show (w, false) ∈ Prod.fst ⁻¹' W from hw) z scale hs P Q hp hq hpS hqS huse
  refine ⟨F, hF, fun j => ⟨(h j).1, ?_⟩⟩
  obtain ⟨q, hq, post, hpost, harcs⟩ := (h j).2.2
  refine G.lower_walk_end hup post rfl hpost fun e he => ?_
  have hem : e ∈ q.arcs := by rw [harcs]; exact List.mem_append_left _ he
  have hc := (q.counts_pos e).2 hem
  have hl : q.counts e ≤ (G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)).pathUsage Q e :=
    List.le_sum_of_mem (List.mem_map_of_mem hq)
  have hr : (0 : ℚ) < ((G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)).pathUsage Q e : ℚ) :=
    by exact_mod_cast hc.trans_le hl
  by_contra! hn
  have hz := le_antisymm hn (hpos e)
  have hu := huse e
  rw [hz, mul_zero] at hu
  have : (0 : ℚ) ≤ ((G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)).pathUsage P e : ℚ) := by positivity
  linarith

end SmallCut

end ATSP.Network
