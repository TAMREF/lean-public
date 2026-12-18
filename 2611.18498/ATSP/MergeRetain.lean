import ATSP.MergePrune

open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype A] (G : Network V A)

omit [Fintype A] in
theorem circuit_reach {F : A → ℕ} {P : G.Circuit}
    (hle : ∀ a, P.counts a ≤ F a) {u v : V} (hu : u ∈ P.2.vertices)
    (hv : v ∈ P.2.vertices) : G.weakReach F u v :=
  (G.weakReach_symm (P.2.weakReach_of_counts_le hle hu)).trans (P.2.weakReach_of_counts_le hle hv)

omit [Fintype A] in
private theorem filter_counts_at (C : List G.Circuit) (p : G.Circuit → Bool) (a : A)
    (h : ∀ P ∈ C, a ∈ P.2.arcs → p P = true) :
    ((C.filter p).map Circuit.counts).sum a = (C.map Circuit.counts).sum a := by
  induction C with
  | nil => rfl
  | cons P C ih =>
    have ht := ih (fun Q hQ hQa => h Q (List.mem_cons_of_mem _ hQ) hQa)
    by_cases hp : p P = true
    · simp [hp, ht]
    · have ha : P.counts a = 0 := Nat.eq_zero_of_not_pos fun hn =>
        hp (h P List.mem_cons_self ((P.2.counts_pos a).mp hn))
      simp [Bool.eq_false_iff.mpr hp, ht, ha]

/-- Retain the local cover and search circuits in one tentative component.
All paths inside that component survive the retention. A crossing of a
permanent component supplies a new arc, which gives strict progress. -/
theorem retain_merge_region (B : G.Backbone) (H Fback : A → ℕ)
    (C : List G.Circuit) {v : V}
    (hback : ∀ a, 0 < Fback a →
      G.weakReach (B.arcs + (H + (Fback + (C.map Circuit.counts).sum))) B.root (G.tail a))
    (hsep : ¬ G.weakReach (B.arcs + (H + (Fback + (C.map Circuit.counts).sum))) B.root v)
    (hcross : 0 < G.incoming (Fback + (C.map Circuit.counts).sum)
      {u | G.weakReach (B.arcs + H) v u}) :
    ∃ K : List G.Circuit,
      let Z := {u | G.weakReach (B.arcs + (H + (Fback + (C.map Circuit.counts).sum))) v u}
      K = C.filter (fun P => decide (P.1 ∈ Z)) ∧
      (∀ P ∈ K, P.2.vertices ⊆ Z) ∧
      (∀ u ∈ Z, G.weakReach (B.arcs + (H + (K.map Circuit.counts).sum)) v u) ∧
      ∃ a, H a = 0 ∧ 0 < (K.map Circuit.counts).sum a := by
  let X := (C.map Circuit.counts).sum
  let allArcs := B.arcs + (H + (Fback + X))
  let Z := {u | G.weakReach allArcs v u}
  let K := C.filter (fun P => decide (P.1 ∈ Z))
  let Y := (K.map Circuit.counts).sum
  have hX (a : A) : X a ≤ allArcs a := by
    change X a ≤ B.arcs a + (H a + (Fback a + X a))
    omega
  have hy (a : A) (ha : G.tail a ∈ Z) : Y a = X a := by
    apply G.filter_counts_at C _ a
    intro P hP hp
    have hr := G.circuit_reach (fun e => (circuit_count_le hP e).trans (hX e))
      (P.2.endpoints_mem hp).1 P.2.start_mem
    exact decide_eq_true (ha.trans hr)
  have hz (a : A) (ha : G.tail a ∈ Z) : Fback a = 0 :=
    Nat.eq_zero_of_not_pos fun hp => hsep ((hback a hp).trans (G.weakReach_symm ha))
  refine ⟨K, rfl, ?_, ?_, ?_⟩
  · intro P hP u hu
    obtain ⟨hPC, hPZ⟩ := List.mem_filter.mp hP
    have hp : P.1 ∈ Z := of_decide_eq_true hPZ
    exact hp.trans (P.2.weakReach_of_counts_le (fun e => (circuit_count_le hPC e).trans (hX e)) hu)
  · intro u hu
    change G.weakReach allArcs v u at hu
    induction hu with
    | refl => exact .refl
    | tail hs ht ih =>
      obtain ⟨a, ha, ht⟩ := ht
      have hn : G.tail a ∈ Z := ht.elim (fun h => h.1 ▸ hs)
        (fun h => h.2 ▸ (Relation.ReflTransGen.tail hs ⟨a, ha, ht⟩))
      refine .tail ih ⟨a, ?_, ht⟩
      change 0 < B.arcs a + (H a + Y a)
      change 0 < B.arcs a + (H a + (Fback a + X a)) at ha
      simpa only [hy a hn, hz a hn, zero_add] using ha
  · have hnon : G.incoming (Fback + X) {u | G.weakReach (B.arcs + H) v u} ≠ 0 := hcross.ne'
    unfold incoming at hnon
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnon
    split at ha
    · rename_i he
      have ha' : 0 < Fback a + X a := Nat.pos_of_ne_zero ha
      have harc : 0 < allArcs a := by change 0 < B.arcs a + (H a + (Fback a + X a)); omega
      have hsub (a : A) : (B.arcs + H) a ≤ allArcs a := by
        change B.arcs a + H a ≤ B.arcs a + (H a + (Fback a + X a))
        omega
      have hZ : G.tail a ∈ Z :=
        (G.weakReach_mono hsub he.2).trans (G.weakReach_symm (G.weakReach_arc harc))
      have hzero : H a = 0 := Nat.eq_zero_of_not_pos fun hp =>
        he.1 (he.2.trans (G.weakReach_symm (G.weakReach_arc (hp.trans_le (Nat.le_add_left ..)))))
      refine ⟨a, hzero, ?_⟩
      change 0 < Y a
      rw [hy a hZ]
      simpa only [hz a hZ, zero_add] using ha'
    · contradiction

end ATSP.Network
