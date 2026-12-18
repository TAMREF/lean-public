import ATSP.MergeRetain

open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] (G : Network V A)

noncomputable def componentIndices (idx : V → ℕ) (F : A → ℕ) : Finset ℕ :=
  (Finset.univ.image idx).filter fun i =>
    ∃ u, idx u = i ∧ ∀ v, G.weakReach F u v → i ≤ idx v

theorem componentIndices_spec (idx : V → ℕ) (F : A → ℕ) (i : ℕ) :
    i ∈ G.componentIndices idx F ↔ ∃ u, idx u = i ∧ ∀ v, G.weakReach F u v → i ≤ idx v := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, ?_⟩
  rintro ⟨u, hu, hmin⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩, u, hu, hmin⟩

private theorem component_minimum (idx : V → ℕ) (F : A → ℕ) (v : V) :
    ∃ u, G.weakReach F v u ∧ ∀ w, G.weakReach F v w → idx u ≤ idx w := by
  let Z := Finset.univ.filter fun w => G.weakReach F v w
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image Z idx
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2,
    fun w hw => hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩

/-- Search on the tentative quotient union. The actual stored circuits have
distinct charge indices. Their endpoints witness the strict decrease of the
component index, so if their component is retained the same charge cannot
occur in a subsequent cover call. -/
theorem search_merge_circuits
    (idx : V → ℕ) (root : V) (hroot : idx root = 0)
    (admissible : G.Circuit → Prop) (raw : G.Circuit → ℝ) (budget : ℕ → ℝ)
    (N : A → ℕ)
    (hblock : ∀ u v, idx u = idx v → G.weakReach N u v) :
    ∃ X : List (ℕ × G.Circuit),
      let M := N + (X.map (fun x => x.2.counts)).sum
      (X.map Prod.fst).Nodup ∧
      (∀ p ∈ X, p.1 ∈ G.componentIndices idx N ∧ admissible p.2 ∧ raw p.2 ≤ budget p.1 ∧
        ∃ u ∈ p.2.2.vertices, ∃ a b, idx a = p.1 ∧ idx b < p.1 ∧
          G.weakReach M u a ∧ G.weakReach M u b) ∧
      ((∀ v, G.weakReach M root v) ∨
        ∃ u, ¬ G.weakReach M root u ∧
          (∀ v, G.weakReach M u v → idx u ≤ idx v) ∧
          (∀ v ∈ G.componentIndices idx M, v ≤ idx u) ∧
          ∀ C, admissible C → Crosses C.2.vertices {v | G.weakReach M u v} →
            budget (idx u) < raw C) := by
  classical
  let remaining (N : A → ℕ) := (G.componentIndices idx N).card
  induction N using (measure remaining).wf.induction with
  | h N ih =>
    by_cases hconn : ∀ v, G.weakReach N root v
    · exact ⟨[], List.nodup_nil, by simp, Or.inl (by simpa using hconn)⟩
    push Not at hconn
    obtain ⟨v, hv⟩ := hconn
    obtain ⟨m, hm, hmmin⟩ := G.component_minimum idx N v
    have hmpos : 0 < idx m := by
      by_contra! hz
      have hzero : idx m = idx root := by omega
      exact hv ((hblock _ _ hzero.symm).trans (G.weakReach_symm hm))
    have hmmem : idx m ∈ G.componentIndices idx N :=
      (G.componentIndices_spec idx N _).2 ⟨m, rfl, fun w hw => hmmin w (hm.trans hw)⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (G.componentIndices idx N) id ⟨_, hmmem⟩
    obtain ⟨u, hu, humin⟩ := (G.componentIndices_spec idx N i).1 hi
    have hupos : 0 < idx u := hmpos.trans_le (hu ▸ hmax _ hmmem)
    have hsep : ¬ G.weakReach N root u := by
      intro h
      have hle := humin root (G.weakReach_symm h)
      omega
    let Z := {w | G.weakReach N u w}
    by_cases hex : ∃ C : G.Circuit, admissible C ∧ Crosses C.2.vertices Z ∧ raw C ≤ budget i
    · obtain ⟨C, hc, hcross, hcheap⟩ := hex
      obtain ⟨⟨p, hp, hpZ⟩, ⟨q, hq, hqZ⟩⟩ := hcross
      obtain ⟨l, hl, hlmin⟩ := G.component_minimum idx N q
      have hlmem : idx l ∈ G.componentIndices idx N :=
        (G.componentIndices_spec idx N _).2 ⟨l, rfl, fun w hw => hlmin w (hl.trans hw)⟩
      have hlt : idx l < i := by
        refine lt_of_le_of_ne (hmax _ hlmem) fun he => hqZ ?_
        exact (hblock u l (hu.trans he.symm)).trans (G.weakReach_symm hl)
      let N' := N + C.counts
      have hpq : G.weakReach N' p q :=
        (G.weakReach_symm (C.2.weakReach_of_counts_le (fun e => Nat.le_add_left ..) hp)).trans
          (C.2.weakReach_of_counts_le (fun e => Nat.le_add_left ..) hq)
      have hpu : G.weakReach N' p u := G.weakReach_add_left (G.weakReach_symm hpZ)
      have hpl : G.weakReach N' p l := hpq.trans (G.weakReach_add_left hl)
      have hincl : G.componentIndices idx N' ⊆ G.componentIndices idx N := by
        intro j hj
        obtain ⟨w, hw, hmin⟩ := (G.componentIndices_spec idx N' j).1 hj
        exact (G.componentIndices_spec idx N j).2 ⟨w, hw, fun v hv => hmin v (G.weakReach_add_left hv)⟩
      have hi' : i ∉ G.componentIndices idx N' := by
        intro h
        obtain ⟨w, hw, hmin⟩ := (G.componentIndices_spec idx N' i).1 h
        have hwl := (G.weakReach_add_left (hblock w u (hw.trans hu.symm))).trans
          ((G.weakReach_symm hpu).trans hpl)
        exact (Nat.not_le_of_gt hlt) (hmin l hwl)
      have hsm : remaining N' < remaining N :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hincl, fun h => hi' (h.symm ▸ hi)⟩)
      obtain ⟨Y, hY, hYspec, hterm⟩ := ih N' hsm fun a b hab => G.weakReach_add_left (hblock a b hab)
      refine ⟨(i, C) :: Y, List.nodup_cons.mpr ⟨?_, hY⟩, ?_, ?_⟩
      · intro h
        obtain ⟨j, hj, hej⟩ := List.mem_map.mp h
        change j.1 = i at hej
        exact hi' (hej ▸ (hYspec j hj).1)
      · intro j hj
        have heq : N + (List.map (fun x : ℕ × G.Circuit => x.2.counts) ((i, C) :: Y)).sum =
            N' + (Y.map (fun x => x.2.counts)).sum := by
          simp only [N', List.map_cons, List.sum_cons, add_assoc]
        rw [heq]
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨hi, hc, hcheap, p, hp, u, l, hu, hlt, G.weakReach_add_left hpu, G.weakReach_add_left hpl⟩
        · obtain ⟨ha, hb⟩ := hYspec j hj
          exact ⟨hincl ha, hb⟩
      · simpa only [N', List.map_cons, List.sum_cons, add_assoc] using hterm
    · refine ⟨[], List.nodup_nil, by simp, Or.inr ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      refine ⟨u, hsep, fun w hw => hu.symm ▸ humin w hw, ?_, ?_⟩
      · exact fun j hj => hu.symm ▸ hmax j hj
      · intro C hc hcross
        rw [hu]
        exact lt_of_not_ge fun h => hex ⟨C, hc, hcross, h⟩

end ATSP.Network
