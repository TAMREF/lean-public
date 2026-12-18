import ATSP.MergeSearch

open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- The circuits eligible for either pruning or a local search. -/
def LocalMergeCircuit (B : G.Backbone) (D : G.MergeCoverInput B) (C : G.Circuit) : Prop :=
  C.2.arcs ≠ [] ∧ C.2.vertexList.tail.Nodup ∧
    (∀ v ∈ C.2.vertices, v ∉ B.vertices) ∧
    ∀ a ∈ C.2.arcs, D.rank (G.tail a) = D.rank (G.head a)

omit [Fintype A] in
private theorem componentIndices_mono (idx : V → ℕ) {H K : A → ℕ}
    (h : ∀ a, H a ≤ K a) : G.componentIndices idx K ⊆ G.componentIndices idx H := by
  intro i hi
  obtain ⟨u, hu, hmin⟩ := (G.componentIndices_spec idx K i).1 hi
  exact (G.componentIndices_spec idx H i).2 ⟨u, hu, fun v hv => hmin v (G.weakReach_mono h hv)⟩

/-- The retained cover batches are separated by actual calls to the cover
theorem. The anchor sets of distinct batches are disjoint. Each batch has
degree at most two at designated vertices. Search circuits carry their
own distinct charge indices. -/
structure FinishedMerge (B : G.Backbone) (D : G.MergeCoverInput B)
    (idx : V → ℕ) (anchor : G.Circuit → ℕ) (raw : G.Circuit → ℝ)
    (budget : ℕ → ℝ) (H : A → ℕ) where
  batches : List (List G.Circuit)
  searches : List (ℕ × G.Circuit)
  terminalLocal : List G.Circuit
  terminalBack : List G.coverSplit.Circuit
  batchDegree : ∀ batch ∈ batches, ∀ v ∈ D.designated,
    G.indegree (batch.map Circuit.counts).sum v ≤ 2
  batchAnchors : batches.Pairwise (fun l r => ∀ P ∈ l, ∀ Q ∈ r, anchor P ≠ anchor Q)
  batchCrossing : ∀ batch ∈ batches, ∀ P ∈ batch,
     ∃ a ∈ P.2.arcs, ¬ G.weakReach (B.arcs + H) (G.tail a) (G.head a)
  searchCharges : (searches.map Prod.fst).Nodup
  searchSpec : ∀ p ∈ searches, p.1 ∈ G.componentIndices idx (B.arcs + H) ∧ raw p.2 ≤ budget p.1
  localCircuits : ∀ P ∈ batches.flatten ++ searches.map Prod.snd ++ terminalLocal,
    G.LocalMergeCircuit B D P
  connected : ∀ v, G.weakReach
    (B.arcs + ((H + ((batches.flatten.map Circuit.counts).sum +
        (searches.map (fun p => p.2.counts)).sum)) +
      (coverProjection (terminalBack.map Circuit.counts).sum +
        (terminalLocal.map Circuit.counts).sum))) B.root v
  terminalDegree : ∀ v ∈ D.designated,
    let F := coverProjection (terminalBack.map Circuit.counts).sum + (terminalLocal.map Circuit.counts).sum
    G.indegree F v ≤ 4 ∧ ((∀ w ∈ B.vertices, ¬ G.weakReach F v w) → G.indegree F v ≤ 2)
  terminalCost : multisetCost D.objective
    (coverProjection (terminalBack.map Circuit.counts).sum + (terminalLocal.map Circuit.counts).sum) ≤
      2 * cost D.objective (fun a => (D.x a : ℝ))
  terminalSupport : ∀ e, 0 < (terminalBack.map Circuit.counts).sum e →
    G.CoverSplitAllowed D.x D.rank B.vertices e

/-- Run one stage of the merging proof. A restart supplies its actual
crossing circuit. Otherwise the output records the retained pieces and
proves the charge uniqueness directly from the failed searches. -/
theorem merge_stage (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (rounding : BoundedCirculationRounding) (B : G.Backbone) (D : G.MergeCoverInput B)
    (idx : V → ℕ) (hroot : idx B.root = 0)
    (anchor : G.Circuit → ℕ)
    (hanchor : ∀ P, G.LocalMergeCircuit B D P →
      (∃ v ∈ P.2.vertices, idx v = anchor P) ∧ ∀ v ∈ P.2.vertices, anchor P ≤ idx v)
    (raw : G.Circuit → ℝ) (budget : ℕ → ℝ) (hbudget : ∀ ⦃i j⦄, 0 < i → i ≤ j → budget j ≤ budget i)
    (passes : G.Circuit → Prop)
    (hcheap : ∀ P, G.LocalMergeCircuit B D P → passes P → raw P ≤ budget (anchor P))
    (H : A → ℕ)
    (hblock : ∀ u v, idx u = idx v → G.weakReach (B.arcs + H) u v)
    (hlocal : ∀ a, 0 < H a → D.rank (G.tail a) = D.rank (G.head a)) :
    (∃ P, G.LocalMergeCircuit B D P ∧ ¬ passes P ∧
      ∃ a ∈ P.2.arcs, ¬ G.weakReach (B.arcs + H) (G.tail a) (G.head a)) ∨
    ∃ result : G.FinishedMerge B D idx anchor raw budget H,
      ∀ batch ∈ result.batches, ∀ P ∈ batch, passes P := by
  classical
  let unused (H : A → ℕ) := (Finset.univ.filter fun a => H a = 0).card
  induction H using (measure unused).wf.induction with
  | h H ih =>
    let N := B.arcs + H
    obtain ⟨back, C, hcross, hC, hback, hdeg, hcost, hall⟩ :=
      G.merge_pruned_cover lp maxflow rounding B D H hlocal
    let Fb := coverProjection (back.map Circuit.counts).sum
    let Fc := (C.map Circuit.counts).sum
    let F := Fb + Fc
    have hCS (P : G.Circuit) (hP : P ∈ C) :
        G.LocalMergeCircuit B D P ∧
          ∃ a ∈ P.2.arcs, ¬ G.weakReach N (G.tail a) (G.head a) := by
      obtain ⟨hn, hs, hv, ha, hcr⟩ := hC P hP
      exact ⟨⟨hn, hs, hv, ha⟩, hcr⟩
    by_cases hbad : ∃ P ∈ C, ¬ passes P
    · obtain ⟨P, hp, hpass⟩ := hbad
      exact Or.inl ⟨P, (hCS P hp).1, hpass, (hCS P hp).2⟩
    push Not at hbad
    have htent (u v : V) (he : idx u = idx v) :
        G.weakReach (B.arcs + (H + F)) u v :=
      G.weakReach_mono (fun a => by
        change B.arcs a + H a ≤ B.arcs a + (H a + F a)
        omega) (hblock u v he)
    obtain ⟨X, hXn, hX, hterm⟩ := G.search_merge_circuits idx B.root hroot
      (G.LocalMergeCircuit B D) raw budget (B.arcs + (H + F)) htent
    let Fx := (X.map (fun p => p.2.counts)).sum
    let M := (B.arcs + (H + F)) + Fx
    have hNM (a : A) : N a ≤ M a := by
      change B.arcs a + H a ≤ B.arcs a + (H a + F a) + Fx a
      omega
    have hNT (a : A) : N a ≤ (B.arcs + (H + F)) a := by
      change B.arcs a + H a ≤ B.arcs a + (H a + F a)
      omega
    have hXspec (p : ℕ × G.Circuit) (hp : p ∈ X) :
        p.1 ∈ G.componentIndices idx N ∧ raw p.2 ≤ budget p.1 :=
      ⟨G.componentIndices_mono idx hNT (hX p hp).1, (hX p hp).2.2.1⟩
    rcases hterm with hc | ⟨u, hsep, hmin, -, hfailed⟩
    · refine Or.inr ⟨{
        batches := []
        searches := X
        terminalLocal := C
        terminalBack := back
        batchDegree := by simp
        batchAnchors := .nil
        batchCrossing := by simp
        searchCharges := hXn
        searchSpec := hXspec
        localCircuits := ?_
        connected := ?_
        terminalDegree := fun v hv => ⟨(hdeg v hv).1, (hdeg v hv).2.2⟩
        terminalCost := hcost
        terminalSupport := hall
      }, by simp⟩
      · intro P hp
        simp only [List.flatten_nil, List.nil_append, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨j, hj, rfl⟩ | hp
        · exact (hX j hj).2.1
        · exact (hCS P hp).1
      · intro v
        have he : M = B.arcs + ((H + (0 + Fx)) + F) := by
          dsimp [M]
          ac_rfl
        exact he ▸ hc v
    have hupos : 0 < idx u := by
      by_contra! h
      exact hsep (G.weakReach_mono hNM (hblock B.root u (by omega)))
    let Z := {v | G.weakReach M u v}
    let keep (P : G.Circuit) : Bool := decide (P.1 ∈ Z)
    let C' := C.filter keep
    let X' := X.filter (fun p => keep p.2)
    let addC := (C'.map Circuit.counts).sum
    let addX := (X'.map (fun p => p.2.counts)).sum
    let H' := H + (addC + addX)
    let N' := B.arcs + H'
    have hNM' (a : A) : N a ≤ N' a := by
      change B.arcs a + H a ≤ B.arcs a + (H a + (addC a + addX a))
      omega
    have hproject :
        ((C ++ X.map Prod.snd).map Circuit.counts).sum = Fc + Fx := by
      simp [Fc, Fx, List.map_map, Function.comp_def]
    have hM : B.arcs + (H + (Fb + ((C ++ X.map Prod.snd).map Circuit.counts).sum)) = M := by
      rw [hproject]
      dsimp [M, F]
      ac_rfl
    have hbackM (a : A) (ha : 0 < Fb a) : G.weakReach M B.root (G.tail a) :=
      G.weakReach_mono (fun e => by
        change B.arcs e + F e ≤ B.arcs e + (H e + F e) + Fx e
        omega) (hback a ha)
    have hcross' : 0 < G.incoming
        (Fb + ((C ++ X.map Prod.snd).map Circuit.counts).sum) {v | G.weakReach N u v} := by
      have hcr := hcross _ ⟨u, fun h => hsep (G.weakReach_mono hNM h), rfl⟩
      rw [hproject]
      unfold incoming at *
      refine hcr.trans_le (Finset.sum_le_sum fun a _ => ?_)
      split
      · change Fb a + Fc a ≤ Fb a + (Fc a + Fx a)
        omega
      · exact le_rfl
    obtain ⟨K, hK, hKZ, hretain, a, ha, hpa⟩ :=
      G.retain_merge_region B H Fb (C ++ X.map Prod.snd)
        (fun e he => hM.symm ▸ hbackM e he) (hM.symm ▸ hsep) hcross'
    have hK' : K = C' ++ X'.map Prod.snd := by
      simpa only [hM, C', X', keep, Z, List.filter_append, List.filter_map, Function.comp_def] using hK
    have hKcounts : (K.map Circuit.counts).sum = addC + addX := by
      rw [hK']
      simp [addC, addX, List.map_map, Function.comp_def]
    have hKZ' (P : G.Circuit) (hp : P ∈ K) : P.2.vertices ⊆ Z := by
      simpa only [hM] using hKZ P hp
    have hret (v : V) (hv : v ∈ Z) : G.weakReach N' u v := by
      change G.weakReach M u v at hv
      rw [← hM] at hv
      simpa only [hKcounts] using hretain v hv
    have hprog : unused H' < unused H := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro e he
        obtain ⟨-, hz⟩ := Finset.mem_filter.mp he
        change H e + (addC e + addX e) = 0 at hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro he
        have hm : a ∈ Finset.univ.filter (fun e => H e = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        have hz := (Finset.mem_filter.mp (he.symm ▸ hm)).2
        change H a + (addC a + addX a) = 0 at hz
        rw [hKcounts] at hpa
        change 0 < addC a + addX a at hpa
        omega
    have hLC (P : G.Circuit) (hp : P ∈ C') : G.LocalMergeCircuit B D P :=
      (hCS P (List.mem_filter.mp hp).1).1
    have hLX (p : ℕ × G.Circuit) (hp : p ∈ X') : G.LocalMergeCircuit B D p.2 :=
      (hX p (List.mem_filter.mp hp).1).2.1
    have hKloc (P : G.Circuit) (hp : P ∈ K) : G.LocalMergeCircuit B D P := by
      rw [hK'] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hLC P hp
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        exact hLX j hj
    have hlocal' (e : A) (he : 0 < H' e) : D.rank (G.tail e) = D.rank (G.head e) := by
      by_cases h : 0 < H e
      · exact hlocal e h
      have hk : 0 < (K.map Circuit.counts).sum e := by
        rw [hKcounts]
        change 0 < addC e + addX e
        change 0 < H e + (addC e + addX e) at he
        omega
      obtain ⟨P, hp, he⟩ := circuit_of_positive K e hk
      exact (hKloc P hp).2.2.2 e he
    rcases ih H' hprog (fun v w he => G.weakReach_mono hNM' (hblock v w he)) hlocal' with
      ⟨P, hP, hno, a, ha, hna⟩ | ⟨result, hpass⟩
    · exact Or.inl ⟨P, hP, hno, a, ha, fun h => hna (G.weakReach_mono hNM' h)⟩
    have hCJ (P : G.Circuit) (hp : P ∈ C') : P.2.vertices ⊆ Z :=
      hKZ' P (hK'.symm ▸ List.mem_append_left _ hp)
    have hXJ (p : ℕ × G.Circuit) (hp : p ∈ X') : p.2.2.vertices ⊆ Z :=
      hKZ' _ (hK'.symm ▸ List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    have hnoX (p : ℕ × G.Circuit) (hp : p ∈ X') :
        p.1 ∉ G.componentIndices idx N' := by
      obtain ⟨-, -, -, v, hv, a, b, hai, hbi, hva, hvb⟩ := hX p (List.mem_filter.mp hp).1
      have hZ : v ∈ Z := hXJ p hp hv
      have haZ : a ∈ Z := hZ.trans hva
      have hbZ : b ∈ Z := hZ.trans hvb
      intro hp'
      obtain ⟨w, hw, hwm⟩ := (G.componentIndices_spec idx N' _).1 hp'
      have hwa : G.weakReach N' w a := G.weakReach_mono hNM' (hblock w a (hw.trans hai.symm))
      exact (Nat.not_le_of_gt hbi) (hwm b (hwa.trans ((G.weakReach_symm (hret a haZ)).trans (hret b hbZ))))
    have hnoC (P : G.Circuit) (hp : P ∈ C') (Q : G.Circuit) (hQ : G.LocalMergeCircuit B D Q)
        (hpassQ : passes Q)
        (hQcr : ∃ a ∈ Q.2.arcs, ¬ G.weakReach N' (G.tail a) (G.head a)) :
        anchor P ≠ anchor Q := by
      intro he
      obtain ⟨p, hpv, hpidx⟩ := (hanchor P (hLC P hp)).1
      obtain ⟨q, hqv, hqidx⟩ := (hanchor Q hQ).1
      have hpZ : p ∈ Z := hCJ P hp hpv
      have hqZ : q ∈ Z := hpZ.trans (G.weakReach_mono hNM (hblock p q (hpidx.trans (he.trans hqidx.symm))))
      obtain ⟨a, ha, hn⟩ := hQcr
      have hout : (Q.2.vertices \ Z).Nonempty := by
        by_contra h
        have hin (v : V) (hv : v ∈ Q.2.vertices) : v ∈ Z := by
          by_contra hz
          exact h ⟨v, hv, hz⟩
        have ht := hret _ (hin _ (Q.2.endpoints_mem ha).1)
        have hh := hret _ (hin _ (Q.2.endpoints_mem ha).2)
        exact hn ((G.weakReach_symm ht).trans hh)
      have hle : raw Q ≤ budget (idx u) :=
        (hcheap Q hQ hpassQ).trans (hbudget hupos (he ▸ hpidx ▸ hmin p hpZ))
      exact (not_lt_of_ge hle) (hfailed Q hQ ⟨⟨q, hqv, hqZ⟩, hout⟩)
    have hCg (v : V) (hv : v ∈ D.designated) : G.indegree addC v ≤ 2 := by
      refine le_trans ?_ (hdeg v hv).2.1
      apply Finset.sum_le_sum
      intro e _
      split
      · rw [counts_partition C keep]
        exact Nat.le_add_right _ _
      · exact le_rfl
    refine Or.inr ⟨{
      batches := C' :: result.batches
      searches := X' ++ result.searches
      terminalLocal := result.terminalLocal
      terminalBack := result.terminalBack
      batchDegree := ?_
      batchAnchors := List.pairwise_cons.mpr ⟨?_, result.batchAnchors⟩
      batchCrossing := ?_
      searchCharges := ?_
      searchSpec := ?_
      localCircuits := ?_
      connected := ?_
      terminalDegree := result.terminalDegree
      terminalCost := result.terminalCost
      terminalSupport := result.terminalSupport
    }, ?_⟩
    · intro batch hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hCg
      · exact result.batchDegree batch hb
    · intro batch hb P hp Q hq
      have hQl := result.localCircuits Q (by
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatten.mpr ⟨batch, hb, hq⟩)))
      exact hnoC P hp Q hQl (hpass batch hb Q hq) (result.batchCrossing batch hb Q hq)
    · intro batch hb P hp
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hCS P (List.mem_filter.mp hp).1).2
      · obtain ⟨e, he, hn⟩ := result.batchCrossing batch hb P hp
        exact ⟨e, he, fun h => hn (G.weakReach_mono hNM' h)⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hXn.sublist ((List.filter_sublist (l := X)).map _), result.searchCharges, ?_⟩
      intro i hi j hj hne
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hi
      obtain ⟨q, hq, he'⟩ := List.mem_map.mp hj
      exact hnoX p hp ((he'.trans (hne.symm.trans he.symm)) ▸ (result.searchSpec q hq).1)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hXspec p (List.mem_filter.mp hp).1
      · obtain ⟨hi, hc⟩ := result.searchSpec p hp
        exact ⟨G.componentIndices_mono idx hNM' hi, hc⟩
    · intro P hp
      simp only [List.flatten_cons, List.map_append, List.mem_append, List.mem_map] at hp
      rcases hp with (((hp | hp) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)) | hp)
      · exact hLC P hp
      · exact result.localCircuits P (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact hLX j hj
      · exact result.localCircuits j.2
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))
      · exact result.localCircuits P (List.mem_append_right _ hp)
    · intro v
      simp only [List.flatten_cons, List.map_append, List.sum_append]
      have hr := result.connected v
      dsimp only [H'] at hr
      rwa [show H + (addC + addX) + ((result.batches.flatten.map Circuit.counts).sum +
        (List.map (fun p => p.2.counts) result.searches).sum) =
        H + ((addC + (result.batches.flatten.map Circuit.counts).sum) +
        (addX + (List.map (fun p => p.2.counts) result.searches).sum)) by ac_rfl] at hr
    · intro batch hb P hp
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hbad P (List.mem_filter.mp hp).1
      · exact hpass batch hb P hp

end ATSP.Network
