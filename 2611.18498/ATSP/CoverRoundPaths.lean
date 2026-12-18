import ATSP.CoverReconstruction

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I] (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)
local notation "E" => (L × Bool × Bool) ⊕ I

set_option maxHeartbeats 1000000 in
/-- Round and restore the selected families simultaneously. The
returned walks are the actual split circuits before and after repair. -/
theorem round_restore_cover_paths (rounding : BoundedCirculationRounding)
    (c : A → ℝ) (z : L → ℚ) (W : I → Set V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (paths : ∀ i, G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W i))
    (hbal : G.coverSplit.Balanced z) (hn : ∀ e, 0 ≤ z e)
    (huse : ∀ i e, (paths i).removed e + (paths i).incoming e + (paths i).outgoing e ≤ z e)
    (hshape : ∀ i, (∀ j, (G.coverSplit.head ((paths i).routes j).entry).2 = true) ∨
      (∀ j, (G.coverSplit.tail ((paths i).routes j).exit).2 = false))
    (hInternalCost : ∀ a, (∃ i, G.tail a ∈ W i) → (∃ i, G.head a ∈ W i) → 0 ≤ c a)
    (entryPrice exitPrice : I → V → ℝ)
    (hRepair : ∀ (i : I) (j l : Fin (paths i).scale),
      ∃ P : G.Walk (G.coverSplit.head ((paths i).routes j).entry).1
          (G.coverSplit.tail ((paths i).routes l).exit).1,
        P.vertices ⊆ W i ∧ P.vertexList.Nodup ∧
        multisetCost c P.counts ≤ entryPrice i (G.coverSplit.head ((paths i).routes j).entry).1 +
          exitPrice i (G.coverSplit.tail ((paths i).routes l).exit).1)
    (budget : ℝ)
    (hPrice : cost (coverSplitCost c) (fun e => (z e : ℝ)) +
      ∑ i, ((∑ j, (entryPrice i (G.coverSplit.head ((paths i).routes j).entry).1 +
          exitPrice i (G.coverSplit.tail ((paths i).routes j).exit).1)) / (2 * ((paths i).scale : ℝ)) -
        cost (coverSplitCost c) (fun e => ((paths i).removed e : ℝ))) ≤ budget) :
    let R := G.coverSplit.coverRerouted (coverOwner W)
    ∃ (Y : E → ℕ) (before : List R.Circuit) (after : List G.coverSplit.Circuit)
      (port : (V × Bool) ⊕ (I × Bool) → V × Bool),
      R.Balanced Y ∧ Y = (before.map Circuit.counts).sum ∧
      List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
        Q.1 = port P.1 ∧ ∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) before after ∧
      List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
        (P.2.vertexList.map port).Sublist Q.2.vertexList) before after ∧
      (∀ v, port (.inl v) = v) ∧
      (∀ i b, (port (.inr (i, b))).1 ∈ W i) ∧
      (∀ v, R.indegree Y (.inl v) ≤ ⌈2 * G.coverSplit.indegree z v⌉₊) ∧
      (∀ v : V × Bool, (∀ i, v.1 ∉ W i) → ⌊2 * G.coverSplit.indegree z v⌋₊ ≤ R.indegree Y (.inl v)) ∧
      (∀ e : L × Bool × Bool, 0 < Y (.inl e) → 0 < z e.1) ∧
      (∀ i, ∃ (entry exit : L × Bool × Bool) (b d : Bool),
        0 < Y (.inl entry) ∧ 0 < Y (.inl exit) ∧
        R.head (.inl entry) = .inr (i, b) ∧ R.tail (.inl exit) = .inr (i, d) ∧
        (∃ j, ((paths i).routes j).entry = entry.1) ∧ (∃ j, ((paths i).routes j).exit = exit.1) ∧
        (∀ e b, 0 < Y (.inl e) → R.head (.inl e) = .inr (i, b) → e = entry) ∧
        (∀ e d, 0 < Y (.inl e) → R.tail (.inl e) = .inr (i, d) → e = exit)) ∧
      (∀ e, 0 < Y e →
        (∃ v : V, (∃ i, v ∈ W i) ∧ R.tail e = .inl (v, false)) →
        (∃ v : V, (∃ i, v ∈ W i) ∧ R.head e = .inl (v, false)) →
        ¬R.directedReach (R.internalSupport (fun e => (Y e : ℝ))
          {u | ∃ v : V, (∃ i, v ∈ W i) ∧ u = .inl (v, false)}) (R.head e) (R.tail e)) ∧
      Nonempty (G.CoverRepairTrace W Y before after) ∧
      G.coverSplit.Balanced (after.map Circuit.counts).sum ∧
      multisetCost (coverSplitCost c) (after.map Circuit.counts).sum ≤ 2 * budget := by
  classical
  let K := G.coverSplit
  let owner := coverOwner W
  let R := K.coverRerouted owner
  have horder (i : I) (j : Fin (paths i).scale) :
      (K.tail ((paths i).routes j).exit).2.toNat ≤ (K.head ((paths i).routes j).entry).2.toNat := by
    rcases hshape i with he | he
    · rw [he j]
      cases (K.tail ((paths i).routes j).exit).2 <;> decide
    · rw [he j]
      exact Nat.zero_le _
  obtain ⟨down, hbalR, hposR, hDegOld, hGate⟩ :=
    K.reroute_path_families W hdisj paths z hbal hn huse horder hshape
  let M (e : L) := z e - ∑ i, (paths i).removed e
  let T (e : L) := ∑ i, (paths i).outgoing e
  let H (e : L) := ∑ i, (paths i).incoming e
  let flow := coverReroutedFlow M T H down
  let a (e : L) := (owner (K.head e)).elim 0 (fun ib => entryPrice ib.1 (K.head e).1)
  let b (e : L) := (owner (K.tail e)).elim 0 (fun ib => exitPrice ib.1 (K.tail e).1)
  let price := coverReroutedCost (I := I) (coverSplitCost c) b a
  let cleanup : Set ((V × Bool) ⊕ (I × Bool)) :=
    {u | ∃ v : V, (∃ i, v ∈ W i) ∧ u = .inl (v, false)}
  obtain ⟨clean, hClean, hCleanBoundary, hRemoved, hCleanAc⟩ := R.cover_cancel_cycles flow hposR cleanup
  have cleanDegree (v : (V × Bool) ⊕ (I × Bool)) (hv : v ∉ cleanup) :
      R.indegree clean v = R.indegree flow v := by
    unfold indegree
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hh : R.head e = v
    · have hn : ¬(R.tail e ∈ cleanup ∧ R.head e ∈ cleanup) := fun h => hv (hh ▸ h.2)
      simp [hh, hCleanBoundary e hn]
    · simp [hh]
  have hGateClean : ∀ i,
      (R.indegree clean (.inr (i, true)) = 1 / 2 ∧
        ∀ e : L × Bool × Bool, R.head (.inl e) = .inr (i, false) → clean (.inl e) = 0) ∨
      (R.indegree clean (.inr (i, false)) = 1 / 2 ∧
        ∀ e : L × Bool × Bool, R.tail (.inl e) = .inr (i, true) → clean (.inl e) = 0) := by
    have ha (i : I) (b : Bool) : Sum.inr (i, b) ∉ cleanup := by simp [cleanup]
    intro i
    rcases hGate i with ⟨h, hzero⟩ | ⟨h, hzero⟩
    · refine Or.inl ⟨(cleanDegree _ (ha i true)).trans h, fun e he => ?_⟩
      exact le_antisymm ((hClean _).2.trans_eq (hzero e he)) (hClean _).1
    · refine Or.inr ⟨(cleanDegree _ (ha i false)).trans h, fun e he => ?_⟩
      exact le_antisymm ((hClean _).2.trans_eq (hzero e he)) (hClean _).1
  have hCleanBal : R.Balanced clean := by
    intro v
    have hs {D : Type} (v : D) (endpoint : E → D) :
        (∑ e, if endpoint e = v then flow e - clean e else 0) =
          (∑ e, if endpoint e = v then flow e else 0) - ∑ e, if endpoint e = v then clean e else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : endpoint e = v <;> simp [h]
    have h := hRemoved v
    have h' := hbalR v
    unfold indegree outdegree at h h' ⊢
    dsimp only at h h' ⊢
    rw [hs v R.head, hs v R.tail] at h
    linarith
  obtain ⟨Y, hY, hCleanZero, hDeg, hCost, hPorts⟩ :=
    K.round_cover_auxiliaries rounding owner clean price hCleanBal (fun e => (hClean e).1) hGateClean
  have hZero (e : E) (he : flow e = 0) : Y e = 0 :=
    hCleanZero e (le_antisymm ((hClean e).2.trans_eq he) (hClean e).1)
  have hCleanPos (e : E) (he : 0 < Y e) : 0 < clean e := by
    by_contra! hn
    exact (ne_of_gt he) (hCleanZero e (le_antisymm hn (hClean e).1))
  choose entry hEntry using fun i => (hPorts i).1
  choose exit hExit using fun i => (hPorts i).2
  have hHeadUse (e : L × Bool × Bool) (he : 0 < Y (.inl e)) (hb : e.2.2 = true) : 0 < H e.1 := by
    by_contra! hh
    have h₀ : H e.1 = 0 := le_antisymm hh (Finset.sum_nonneg fun i _ => (paths i).incoming_nonneg _)
    have hmin : min (T e.1) 0 = 0 :=
      min_eq_right (Finset.sum_nonneg fun i _ => (paths i).outgoing_nonneg _)
    have hz : flow (.inl e) = 0 := by
      change endpointSplit (M e.1) (T e.1) (H e.1) e.2.1 e.2.2 = 0
      rw [hb]
      cases e.2.1 <;> simp only [endpointSplit, h₀, hmin, sub_zero]
    exact (ne_of_gt he) (hZero _ hz)
  have hTailUse (e : L × Bool × Bool) (he : 0 < Y (.inl e)) (hb : e.2.1 = true) : 0 < T e.1 := by
    by_contra! hh
    have h₀ : T e.1 = 0 := le_antisymm hh (Finset.sum_nonneg fun i _ => (paths i).outgoing_nonneg _)
    have hmin : min 0 (H e.1) = 0 :=
      min_eq_left (Finset.sum_nonneg fun i _ => (paths i).incoming_nonneg _)
    have hz : flow (.inl e) = 0 := by
      change endpointSplit (M e.1) (T e.1) (H e.1) e.2.1 e.2.2 = 0
      rw [hb]
      cases e.2.2 <;> simp only [endpointSplit, h₀, hmin, sub_zero]
    exact (ne_of_gt he) (hZero _ hz)
  have hHeadMember (e : L × Bool × Bool) (he : 0 < Y (.inl e)) (hb : e.2.2 = true) :
      ∃ i, (K.head e.1).1 ∈ W i ∧ ∃ j, ((paths i).routes j).entry = e.1 := by
    have h := hHeadUse e he hb
    obtain ⟨i, hi⟩ : ∃ i, 0 < (paths i).incoming e.1 := by
      by_contra! hz
      exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => hz i)) h
    exact ⟨i, ((paths i).incoming_crosses _ hi).2, (paths i).incoming_pos_route _ hi⟩
  have hTailMember (e : L × Bool × Bool) (he : 0 < Y (.inl e)) (hb : e.2.1 = true) :
      ∃ i, (K.tail e.1).1 ∈ W i ∧ ∃ j, ((paths i).routes j).exit = e.1 := by
    have h := hTailUse e he hb
    obtain ⟨i, hi⟩ : ∃ i, 0 < (paths i).outgoing e.1 := by
      by_contra! hz
      exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => hz i)) h
    exact ⟨i, by simpa using ((paths i).outgoing_crosses _ hi).1, (paths i).outgoing_pos_route _ hi⟩
  have hHeadFlag (i : I) : (entry i).2.2 = true := by
    obtain ⟨layer, h⟩ := (hEntry i).1.2
    change reroutedEndpoint owner (K.head (entry i).1) (entry i).2.2 = .inr (i, layer) at h
    cases he : (entry i).2.2
    · simp [reroutedEndpoint, he] at h
    · rfl
  have hTailFlag (i : I) : (exit i).2.1 = true := by
    obtain ⟨layer, h⟩ := (hExit i).1.2
    change reroutedEndpoint owner (K.tail (exit i).1) (exit i).2.1 = .inr (i, layer) at h
    cases he : (exit i).2.1
    · simp [reroutedEndpoint, he] at h
    · rfl
  have hHeadRoute (i : I) : (K.head (entry i).1).1 ∈ W i ∧
      ∃ j, ((paths i).routes j).entry = (entry i).1 := by
    obtain ⟨k, hk, hr⟩ := hHeadMember (entry i) (hEntry i).1.1 (hHeadFlag i)
    obtain ⟨layer, hh⟩ := (hEntry i).1.2
    have h := coverOwner_at hdisj hk
    change reroutedEndpoint owner (K.head (entry i).1) (entry i).2.2 = .inr (i, layer) at hh
    have he : k = i := by
      have he : (k, (K.head (entry i).1).2) = (i, layer) := by
        simpa [reroutedEndpoint, hHeadFlag i, owner, h] using hh
      exact congrArg Prod.fst he
    subst k
    exact ⟨hk, hr⟩
  have hTailRoute (i : I) : (K.tail (exit i).1).1 ∈ W i ∧
      ∃ j, ((paths i).routes j).exit = (exit i).1 := by
    obtain ⟨k, hk, hr⟩ := hTailMember (exit i) (hExit i).1.1 (hTailFlag i)
    obtain ⟨layer, hh⟩ := (hExit i).1.2
    have h := coverOwner_at hdisj hk
    change reroutedEndpoint owner (K.tail (exit i).1) (exit i).2.1 = .inr (i, layer) at hh
    have he : k = i := by
      have he : (k, (K.tail (exit i).1).2) = (i, layer) := by
        simpa [reroutedEndpoint, hTailFlag i, owner, h] using hh
      exact congrArg Prod.fst he
    subst k
    exact ⟨hk, hr⟩
  have hRepair' (i : I) :
      ∃ P : G.Walk (K.head (entry i).1).1 (K.tail (exit i).1).1,
        P.vertices ⊆ W i ∧ P.vertexList.Nodup ∧
        multisetCost c P.counts ≤ a (entry i).1 + b (exit i).1 := by
    obtain ⟨j, hj⟩ := (hHeadRoute i).2
    obtain ⟨l, hl⟩ := (hTailRoute i).2
    have he := hRepair i j l
    rw [hj, hl] at he
    obtain ⟨P, hInside, hSimple, hP⟩ := he
    refine ⟨P, hInside, hSimple, ?_⟩
    simpa [a, b, owner, coverOwner_at hdisj (hHeadRoute i).1,
      coverOwner_at hdisj (hTailRoute i).1] using hP
  choose repair hInside hSimple hRep using hRepair'
  obtain ⟨before, after, hBefore, hAfter, hLabels, hOrdered, hAfterBal, hAfterCost⟩ :=
    G.restore_rerouted_cover owner Y hY
      (fun u i b h => (coverOwner_mem (part := W) h).2)
      (fun e he hb => by
        obtain ⟨i, hi, -⟩ := hHeadMember e he hb
        change (coverOwner W (K.head e.1)).isSome = true
        simp [coverOwner_at hdisj hi])
      (fun e he hb => by
        obtain ⟨i, hi, -⟩ := hTailMember e he hb
        change (coverOwner W (K.tail e.1)).isSome = true
        simp [coverOwner_at hdisj hi])
      entry exit (fun i b e he h => (hEntry i).2.1 e ⟨he, b, h⟩)
      (fun i b e he h => (hExit i).2.1 e ⟨he, b, h⟩) c a b repair hRep
  let port : (V × Bool) ⊕ (I × Bool) → V × Bool :=
    fun v => v.elim id (fun ib => ((K.head (entry ib.1).1).1, ib.2))
  refine ⟨Y, before, after, port, hY, hBefore, hAfter, hOrdered, fun _ => rfl,
    fun i _ => (hHeadRoute i).1, ?_, ?_, ?_, ?_, ?_,
    ⟨⟨entry, exit, hEntry, hExit, repair, hInside, hSimple, hLabels⟩⟩, hAfterBal, ?_⟩
  · intro v
    have hle : R.indegree clean (.inl v) ≤ R.indegree flow (.inl v) := by
      unfold indegree
      exact Finset.sum_le_sum fun e _ => by split; exact (hClean e).2; exact le_rfl
    exact (hDeg (.inl v)).2.trans (Nat.ceil_le_ceil
      (mul_le_mul_of_nonneg_left (hle.trans (hDegOld v)) (by norm_num)))
  · intro v hv
    have he : Sum.inl v ∉ cleanup := by
      rintro ⟨w, ⟨i, hi⟩, he⟩
      have h : v = (w, false) := Sum.inl.inj he
      exact hv i (h.symm ▸ hi)
    have ownerZero (e : L) (he : owner (K.head e) = none) : H e = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply le_antisymm _ ((paths i).incoming_nonneg e)
      by_contra! hn
      have hh := coverOwner_at hdisj ((paths i).incoming_crosses e hn).2
      change coverOwner W (K.head e) = none at he
      rw [he] at hh
      cases hh
    have hf : R.indegree flow (.inl v) = K.indegree z v := by
      change (K.coverRerouted owner).indegree (coverReroutedFlow M T H down) (.inl v) = _
      rw [K.coverRerouted_old_indegree owner M T H down v ownerZero]
      unfold indegree
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hh : K.head e = v
      · have hr (i : I) : (paths i).removed e = 0 := by
          apply le_antisymm _ ((paths i).removed_nonneg e)
          by_contra! hn
          exact hv i (hh ▸ ((paths i).removed_internal e hn).2)
        have hH (i : I) : (paths i).incoming e = 0 := by
          apply le_antisymm _ ((paths i).incoming_nonneg e)
          by_contra! hn
          exact hv i (hh ▸ ((paths i).incoming_crosses e hn).2)
        simp [hh, M, H, hr, hH]
      · simp [hh]
    have h := (hDeg (.inl v)).1
    change ⌊2 * R.indegree clean (.inl v)⌋₊ ≤ R.indegree Y (.inl v) at h
    rwa [cleanDegree _ he, hf] at h
  · rintro ⟨e, t, h⟩ he
    have hM : M e ≤ z e := sub_le_self _ (Finset.sum_nonneg fun i _ => (paths i).removed_nonneg e)
    have hSum : (∑ t : Bool, ∑ h : Bool, endpointSplit (M e) (T e) (H e) t h) = M e := by
      simp only [Fintype.sum_bool, endpointSplit]
      ring
    have hle : flow (.inl (e, t, h)) ≤ M e := by
      rw [← hSum]
      apply (Finset.single_le_sum (f := fun h => endpointSplit (M e) (T e) (H e) t h)
        (fun b _ => hposR (.inl (e, t, b))) (Finset.mem_univ h)).trans
      exact Finset.single_le_sum (f := fun t => ∑ h : Bool, endpointSplit (M e) (T e) (H e) t h)
        (fun b _ => Finset.sum_nonneg fun d _ => hposR (.inl (e, b, d))) (Finset.mem_univ t)
    exact ((hCleanPos _ he).trans_le ((hClean _).2.trans hle)).trans_le hM
  · intro i
    obtain ⟨b, hb⟩ := (hEntry i).1.2
    obtain ⟨d, hd⟩ := (hExit i).1.2
    exact ⟨entry i, exit i, b, d, (hEntry i).1.1, (hExit i).1.1, hb, hd,
      (hHeadRoute i).2, (hTailRoute i).2,
      fun e b he hh => (hEntry i).2.1 e ⟨he, b, hh⟩,
      fun e d he ht => (hExit i).2.1 e ⟨he, d, ht⟩⟩
  · intro e he ht hh hr
    exact hCleanAc e (hCleanPos e he) ht hh (Relation.ReflTransGen.mono
      (fun _ _ ⟨a, ha, htail, hhead⟩ => by
        obtain ⟨ha, ht, hh⟩ := R.internalSupport_pos.1 ha
        have hYp : 0 < Y a := by exact_mod_cast ha
        exact ⟨a, R.internalSupport_pos.2 ⟨by exact_mod_cast hCleanPos a hYp, ht, hh⟩, htail, hhead⟩)
      _ _ hr)
  · apply hAfterCost.trans (hCost.trans _)
    have hCleanCost : cost price (fun e => (clean e : ℝ)) ≤ cost price (fun e => (flow e : ℝ)) := by
      unfold cost
      refine Finset.sum_le_sum fun e _ => ?_
      dsimp only
      by_cases h : R.tail e ∈ cleanup ∧ R.head e ∈ cleanup
      · rcases e with ⟨e, t, b⟩ | i
        · obtain ⟨⟨u, hu, ht⟩, ⟨v, hv, hh⟩⟩ := h
          have htOld : K.tail e = (u, false) := reroutedEndpoint_old ht
          have hhOld : K.head e = (v, false) := reroutedEndpoint_old hh
          have ht0 : t = false := by
            cases t
            · rfl
            · obtain ⟨j, hj⟩ := hu
              have he := coverOwner_at hdisj (show (K.tail e).1 ∈ W j from htOld.symm ▸ hj)
              simp [R, coverRerouted, reroutedEndpoint, owner, he] at ht
          have hh0 : b = false := by
            cases b
            · rfl
            · obtain ⟨j, hj⟩ := hv
              have he := coverOwner_at hdisj (show (K.head e).1 ∈ W j from hhOld.symm ▸ hj)
              simp [R, coverRerouted, reroutedEndpoint, owner, he] at hh
          subst t
          subst b
          have hpr : 0 ≤ price (.inl (e, false, false)) := by
            rcases e with ⟨a, b⟩ | ⟨w, b⟩
            · have ht' : G.tail a = u := congrArg Prod.fst htOld
              have hh' : G.head a = v := congrArg Prod.fst hhOld
              simpa [price, coverReroutedCost, coverSplitCost] using hInternalCost a (ht'.symm ▸ hu) (hh'.symm ▸ hv)
            · simp [price, coverReroutedCost, coverSplitCost]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hClean (.inl (e, false, false))).2) hpr
        · obtain ⟨⟨u, _, hu⟩, _⟩ := h
          cases hu
      · rw [hCleanBoundary e h]
    apply le_trans (mul_le_mul_of_nonneg_left hCleanCost (by norm_num))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change cost (coverReroutedCost (I := I) (coverSplitCost c) b a)
      (fun e => (coverReroutedFlow M T H down e : ℝ)) ≤ budget
    rw [coverRerouted_fractional_cost M T H down]
    have hM : cost (coverSplitCost c) (fun e => (M e : ℝ)) =
        cost (coverSplitCost c) (fun e => (z e : ℝ)) -
          ∑ i, cost (coverSplitCost c) (fun e => ((paths i).removed e : ℝ)) := by
      unfold cost
      simp only [M, ← Rat.coe_castHom, map_sub, map_sum, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := (Finset.univ : Finset L))]
    have linear (q : L → ℝ) (amount : I → L → ℚ) :
        cost q (fun e => (↑(∑ i, amount i e) : ℝ)) =
          ∑ i, cost q (fun e => (amount i e : ℝ)) := by
      unfold cost
      simp only [← Rat.coe_castHom, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    have marginal (q : L → ℝ) (i : I) (label : Fin (paths i).scale → L)
        (weight : Fin (paths i).scale → L → ℚ)
        (hw : ∀ j e, weight j e = if e = label j then 1 else 0) :
        cost q (fun e => (↑((∑ j, weight j e) / (2 * ((paths i).scale : ℚ))) : ℝ)) =
            (∑ j, q (label j)) / (2 * ((paths i).scale : ℝ)) := by
      unfold cost
      simp only [← Rat.coe_castHom, map_div₀, map_sum, map_mul, map_ofNat, map_natCast]
      simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm (s := (Finset.univ : Finset L))]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (label j)]
      · simp [hw]
      · intro e _ he
        simp [hw, he]
      · simp
    rw [hM, show cost b (fun e => (T e : ℝ)) = ∑ i, cost b (fun e => ((paths i).outgoing e : ℝ))
      from linear b _, show cost a (fun e => (H e : ℝ)) = ∑ i, cost a (fun e => ((paths i).incoming e : ℝ))
      from linear a _]
    have hin (i : I) (j : Fin (paths i).scale) :
        a ((paths i).routes j).entry = entryPrice i (K.head ((paths i).routes j).entry).1 := by
      have hm : (K.head ((paths i).routes j).entry).1 ∈ W i := ((paths i).routes j).enters.2
      simp [a, owner, coverOwner_at hdisj hm]
    have hout (i : I) (j : Fin (paths i).scale) :
        b ((paths i).routes j).exit = exitPrice i (K.tail ((paths i).routes j).exit).1 := by
      have hm : (K.tail ((paths i).routes j).exit).1 ∈ W i := by
        simpa using ((paths i).routes j).exits.1
      simp [b, owner, coverOwner_at hdisj hm]
    have ha (i : I) : cost a (fun e => ((paths i).incoming e : ℝ)) =
        (∑ j, entryPrice i (K.head ((paths i).routes j).entry).1) /
          (2 * ((paths i).scale : ℝ)) := by
      calc
        _ = (∑ j, a ((paths i).routes j).entry) / (2 * ((paths i).scale : ℝ)) :=
          marginal a i (fun j => ((paths i).routes j).entry) (fun j => ((paths i).routes j).incoming)
            (fun j e => by
              unfold CoverCrossing.incoming
              by_cases h : e = ((paths i).routes j).entry
              · simp only [if_pos h]
              · simp only [if_neg h])
        _ = _ := by simp only [hin]
    have hb (i : I) : cost b (fun e => ((paths i).outgoing e : ℝ)) =
        (∑ j, exitPrice i (K.tail ((paths i).routes j).exit).1) /
          (2 * ((paths i).scale : ℝ)) := by
      calc
        _ = (∑ j, b ((paths i).routes j).exit) / (2 * ((paths i).scale : ℝ)) :=
          marginal b i (fun j => ((paths i).routes j).exit) (fun j => ((paths i).routes j).outgoing)
            (fun j e => by
              unfold CoverCrossing.outgoing
              by_cases h : e = ((paths i).routes j).exit
              · simp only [if_pos h]
              · simp only [if_neg h])
        _ = _ := by simp only [hout]
    simp only [ha, hb]
    simp only [Finset.sum_add_distrib, add_div, Finset.sum_sub_distrib] at hPrice
    linarith

end ATSP.Network
