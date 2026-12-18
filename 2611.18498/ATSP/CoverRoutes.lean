import ATSP.CoverRoot
import ATSP.CoverReroute

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {U E : Type} (K : Network U E)

/-- A boundary-to-boundary walk keeps both original boundary labels.
Its internal walk lies in the repair region. -/
structure CoverCrossing (R : Set U) where
  entry : E
  exit : E
  inner : K.Walk (K.head entry) (K.tail exit)
  enters : K.enters R entry
  exits : K.enters Rᶜ exit
  inside : inner.vertices ⊆ R

namespace CoverCrossing

variable {K} {R : Set U} [Fintype E]

noncomputable def removed (P : K.CoverCrossing R) (e : E) : ℚ := P.inner.counts e
noncomputable def incoming (P : K.CoverCrossing R) (e : E) : ℚ := if e = P.entry then 1 else 0
noncomputable def outgoing (P : K.CoverCrossing R) (e : E) : ℚ := if e = P.exit then 1 else 0

/-- The old endpoints lose the selected original incoming and
outgoing arcs. The internal path supplies exactly the discrepancy. -/
theorem removal_balance (P : K.CoverCrossing R) (v : U) :
    K.indegree P.removed v + K.indegree P.incoming v =
      K.outdegree P.removed v + K.outdegree P.outgoing v := by
  classical
  have hd := P.inner.rational_flowValue v
  have hin : K.indegree P.incoming v = (if v = K.head P.entry then 1 else 0) := by
    unfold indegree incoming
    rw [Finset.sum_eq_single P.entry]
    · by_cases h : K.head P.entry = v
      · simp [h]
      · simp [h, Ne.symm h]
    · intro e _ he
      simp [he]
    · simp
  have hout : K.outdegree P.outgoing v = (if v = K.tail P.exit then 1 else 0) := by
    unfold outdegree outgoing
    rw [Finset.sum_eq_single P.exit]
    · by_cases h : K.tail P.exit = v
      · simp [h]
      · simp [h, Ne.symm h]
    · intro e _ he
      simp [he]
    · simp
  rw [hin, hout]
  exact hd.symm

end CoverCrossing

/-- Half of a unit of selected walks through one repair region.
The common denominator is a proof representation, since the theorem
has no running-time claim. -/
structure CoverPathFamily (R : Set U) where
  scale : ℕ
  positive : 0 < scale
  routes : Fin scale → K.CoverCrossing R

namespace CoverPathFamily

variable {K} {R : Set U}

noncomputable def removed (F : K.CoverPathFamily R) (e : E) : ℚ :=
  (∑ i, (F.routes i).removed e) / (2 * F.scale)
noncomputable def incoming (F : K.CoverPathFamily R) (e : E) : ℚ :=
  (∑ i, (F.routes i).incoming e) / (2 * F.scale)
noncomputable def outgoing (F : K.CoverPathFamily R) (e : E) : ℚ :=
  (∑ i, (F.routes i).outgoing e) / (2 * F.scale)

theorem removed_nonneg (F : K.CoverPathFamily R) (e : E) : 0 ≤ F.removed e := by
  unfold removed CoverCrossing.removed
  positivity

theorem incoming_nonneg (F : K.CoverPathFamily R) (e : E) : 0 ≤ F.incoming e := by
  unfold incoming CoverCrossing.incoming
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem outgoing_nonneg (F : K.CoverPathFamily R) (e : E) : 0 ≤ F.outgoing e := by
  unfold outgoing CoverCrossing.outgoing
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem removed_internal (F : K.CoverPathFamily R) (e : E) :
    0 < F.removed e → K.tail e ∈ R ∧ K.head e ∈ R := by
  intro hp
  by_contra hn
  have hz : ∀ i, (F.routes i).removed e = 0 := fun i => by
    have hz' := Nat.eq_zero_of_not_pos fun hpos =>
      let h := (F.routes i).inner.endpoints_mem (((F.routes i).inner.counts_pos e).1 hpos)
      hn ⟨(F.routes i).inside h.1, (F.routes i).inside h.2⟩
    simp [CoverCrossing.removed, hz']
  simp [removed, hz] at hp

theorem incoming_crosses (F : K.CoverPathFamily R) (e : E) :
    0 < F.incoming e → K.enters R e := by
  intro hp
  by_contra hn
  have hz : ∀ i, (F.routes i).incoming e = 0 := fun i => by
    have he : e ≠ (F.routes i).entry := fun h => hn (h ▸ (F.routes i).enters)
    simp [CoverCrossing.incoming, he]
  simp [incoming, hz] at hp

theorem outgoing_crosses (F : K.CoverPathFamily R) (e : E) :
    0 < F.outgoing e → K.enters Rᶜ e := by
  intro hp
  by_contra hn
  have hz : ∀ i, (F.routes i).outgoing e = 0 := fun i => by
    have he : e ≠ (F.routes i).exit := fun h => hn (h ▸ (F.routes i).exits)
    simp [CoverCrossing.outgoing, he]
  simp [outgoing, hz] at hp

section Degree

variable [Fintype E]

private theorem degree_of_routes (F : K.CoverPathFamily R) (endpt : E → U) (v : U)
    (x : Fin F.scale → E → ℚ) :
    (∑ e, if endpt e = v then (∑ i, x i e) / (2 * F.scale) else 0) =
      (∑ i, ∑ e, if endpt e = v then x i e else 0) / (2 * F.scale) := by
  have h (e : E) :
      (if endpt e = v then (∑ i, x i e) / (2 * F.scale) else 0) =
        (∑ i, if endpt e = v then x i e else 0) / (2 * F.scale) := by
    by_cases he : endpt e = v <;> simp [he]
  simp_rw [h, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem removal_balance (F : K.CoverPathFamily R) (v : U) :
    K.indegree F.removed v + K.indegree F.incoming v =
      K.outdegree F.removed v + K.outdegree F.outgoing v := by
  unfold indegree outdegree removed incoming outgoing
  rw [F.degree_of_routes, F.degree_of_routes, F.degree_of_routes, F.degree_of_routes,
    ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg (· / (2 * (F.scale : ℚ))) (Finset.sum_congr rfl fun i _ =>
    (F.routes i).removal_balance v)

theorem incoming_mass (F : K.CoverPathFamily R) : ∑ e, F.incoming e = 1 / 2 := by
  unfold incoming CoverCrossing.incoming
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h : (F.scale : ℚ) ≠ 0 := by exact_mod_cast F.positive.ne'
  field_simp

theorem outgoing_mass (F : K.CoverPathFamily R) : ∑ e, F.outgoing e = 1 / 2 := by
  unfold outgoing CoverCrossing.outgoing
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h : (F.scale : ℚ) ≠ 0 := by exact_mod_cast F.positive.ne'
  field_simp

end Degree

theorem incoming_pos_route (F : K.CoverPathFamily R) (e : E) (h : 0 < F.incoming e) :
    ∃ j, (F.routes j).entry = e := by
  classical
  by_contra! hn
  have hz : F.incoming e = 0 := by
    unfold incoming CoverCrossing.incoming
    rw [Finset.sum_eq_zero, zero_div]
    intro j _
    exact if_neg (Ne.symm (hn j))
  exact (ne_of_gt h) hz

theorem outgoing_pos_route (F : K.CoverPathFamily R) (e : E) (h : 0 < F.outgoing e) :
    ∃ j, (F.routes j).exit = e := by
  classical
  by_contra! hn
  have hz : F.outgoing e = 0 := by
    unfold outgoing CoverCrossing.outgoing
    rw [Finset.sum_eq_zero, zero_div]
    intro j _
    exact if_neg (Ne.symm (hn j))
  exact (ne_of_gt h) hz

end CoverPathFamily

end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V E I : Type} [Fintype E] [Fintype I] (K : Network (V × Bool) E)

/-- Every vertex is owned by at most one repair region. Both layer
copies go to the corresponding layer of that auxiliary. -/
noncomputable def coverOwner (part : I → Set V) (v : V × Bool) : Option (I × Bool) :=
  if h : ∃ i, v.1 ∈ part i then some (Classical.choose h, v.2) else none

theorem coverOwner_at {part : I → Set V}
    (disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    {v : V × Bool} {i : I} (hv : v.1 ∈ part i) :
    coverOwner part v = some (i, v.2) := by
  have h : ∃ j, v.1 ∈ part j := ⟨i, hv⟩
  unfold coverOwner
  rw [dif_pos h]
  have he : Classical.choose h = i := by
    by_contra hn
    exact Set.disjoint_left.mp (disjoint _ _ hn) (Classical.choose_spec h) hv
  rw [he]

theorem coverOwner_mem {part : I → Set V} {v : V × Bool} {i : I} {b : Bool}
    (h : coverOwner part v = some (i, b)) : v.1 ∈ part i ∧ v.2 = b := by
  unfold coverOwner at h
  split at h
  · rename_i hsome
    injection h with he
    have hp := Prod.mk.inj he
    exact ⟨hp.1 ▸ Classical.choose_spec hsome, hp.2⟩
  · cases h

private theorem endpoint_sum_sub {D : Type} (ept : E → D) (v : D) (x y : E → ℚ) :
    (∑ e, if ept e = v then x e - y e else 0) =
      (∑ e, if ept e = v then x e else 0) - ∑ e, if ept e = v then y e else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ept e = v <;> simp [h]

private theorem endpoint_sum_parts {D : Type} (ept : E → D) (v : D) (x : I → E → ℚ) :
    (∑ e, if ept e = v then ∑ i, x i e else 0) =
      ∑ i, ∑ e, if ept e = v then x i e else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ept e = v <;> simp [h]

private theorem selected_layer_order (F : K.CoverPathFamily R)
    (h : ∀ i, (K.tail (F.routes i).exit).2.toNat ≤ (K.head (F.routes i).entry).2.toNat) :
    (∑ e, if (K.head e).2 = false then F.incoming e else 0) ≤
      ∑ e, if (K.tail e).2 = false then F.outgoing e else 0 := by
  classical
  have hexpr (ept : E → V × Bool) (label : Fin F.scale → E) :
      (∑ e, if (ept e).2 = false then (∑ i, if e = label i then (1 : ℚ) else 0) /
          (2 * F.scale) else 0) =
        (∑ i, if (ept (label i)).2 = false then (1 : ℚ) else 0) / (2 * F.scale) := by
    have he (e : E) : (if (ept e).2 = false then
          (∑ i, if e = label i then (1 : ℚ) else 0) / (2 * F.scale) else 0) =
        (∑ i, if e = label i then (if (ept e).2 = false then 1 else 0) else 0) /
          (2 * F.scale) := by
      by_cases hb : (ept e).2 = false <;> simp [hb]
    simp_rw [he, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold CoverPathFamily.incoming CoverPathFamily.outgoing CoverCrossing.incoming CoverCrossing.outgoing
  rw [hexpr, hexpr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := h i
  cases he : (K.head (F.routes i).entry).2 <;> cases ht : (K.tail (F.routes i).exit).2 <;>
    simp [he, ht] at hh ⊢

/-- Collect the selected walks of all parts into one rerouting. A
shared boundary arc uses two independent endpoint flags, while an
internal arc can be removed by at most one part. -/
theorem reroute_path_families (part : I → Set V)
    (disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (path : ∀ i, K.CoverPathFamily (Prod.fst ⁻¹' part i))
    (z : E → ℚ) (hz : K.Balanced z) (hpos : ∀ e, 0 ≤ z e)
    (huse : ∀ i e, (path i).removed e + (path i).incoming e + (path i).outgoing e ≤ z e)
    (horder : ∀ i j, (K.tail ((path i).routes j).exit).2.toNat ≤
      (K.head ((path i).routes j).entry).2.toNat)
    (hshape : ∀ i, (∀ j, (K.head ((path i).routes j).entry).2 = true) ∨
      (∀ j, (K.tail ((path i).routes j).exit).2 = false)) :
    ∃ down : I → ℚ,
      let M (e : E) := z e - ∑ i, (path i).removed e
      let T (e : E) := ∑ i, (path i).outgoing e
      let H (e : E) := ∑ i, (path i).incoming e
      let Y := coverReroutedFlow M T H down
      (K.coverRerouted (coverOwner part)).Balanced Y ∧ (∀ e, 0 ≤ Y e) ∧
      (∀ v, (K.coverRerouted (coverOwner part)).indegree Y (.inl v) ≤ K.indegree z v) ∧
      ∀ i,
        ((K.coverRerouted (coverOwner part)).indegree Y (.inr (i, true)) = 1 / 2 ∧
          ∀ e : E × Bool × Bool, (K.coverRerouted (coverOwner part)).head (.inl e) = .inr (i, false) →
            Y (.inl e) = 0) ∨
        ((K.coverRerouted (coverOwner part)).indegree Y (.inr (i, false)) = 1 / 2 ∧
          ∀ e : E × Bool × Bool, (K.coverRerouted (coverOwner part)).tail (.inl e) = .inr (i, true) →
            Y (.inl e) = 0) := by
  classical
  let owner := coverOwner part
  let M (e : E) := z e - ∑ i, (path i).removed e
  let T (e : E) := ∑ i, (path i).outgoing e
  let H (e : E) := ∑ i, (path i).incoming e
  let entry (i : I) (b : Bool) := ∑ e, if (K.head e).2 = b then (path i).incoming e else 0
  let exit (i : I) (b : Bool) := ∑ e, if (K.tail e).2 = b then (path i).outgoing e else 0
  let down (i : I) := exit i false - entry i false
  have hdown (i : I) : 0 ≤ down i := sub_nonneg.mpr (K.selected_layer_order (path i) (horder i))
  have hH (e : E) : 0 ≤ H e := Finset.sum_nonneg fun i _ => (path i).incoming_nonneg e
  have hT (e : E) : 0 ≤ T e := Finset.sum_nonneg fun i _ => (path i).outgoing_nonneg e
  have hDistinct {i j : I} {v : V} (hi : v ∈ part i) (hj : v ∈ part j) : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (disjoint _ _ hn) hi hj
  have hHead (e : E) (i : I) (hi : (K.head e).1 ∈ part i) : H e = (path i).incoming e := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      apply le_antisymm _ ((path j).incoming_nonneg e)
      by_contra! hp
      exact hj (hDistinct ((path j).incoming_crosses e hp).2 hi)
    · simp
  have hTail (e : E) (i : I) (hi : (K.tail e).1 ∈ part i) : T e = (path i).outgoing e := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      apply le_antisymm _ ((path j).outgoing_nonneg e)
      by_contra! hp
      have hJ := ((path j).outgoing_crosses e hp).1
      exact hj (hDistinct (by simpa using hJ) hi)
    · simp
  have hb (e : E) : H e ≤ M e ∧ T e ≤ M e := by
    by_cases hR : ∃ i, 0 < (path i).removed e
    · obtain ⟨i, hi⟩ := hR
      obtain ⟨ht, hh⟩ := (path i).removed_internal e hi
      have hS : (∑ j, (path j).removed e) = (path i).removed e := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          apply le_antisymm _ ((path j).removed_nonneg e)
          by_contra! hp
          exact hj (hDistinct ((path j).removed_internal e hp).1 ht)
        · simp
      have hzH : H e = 0 := by
        rw [hHead e i hh]
        apply le_antisymm _ ((path i).incoming_nonneg e)
        by_contra! hp
        exact ((path i).incoming_crosses e hp).1 ht
      have hzT : T e = 0 := by
        rw [hTail e i ht]
        apply le_antisymm _ ((path i).outgoing_nonneg e)
        by_contra! hp
        exact ((path i).outgoing_crosses e hp).2 hh
      have hM : 0 ≤ M e := by
        dsimp [M]
        rw [hS]
        linarith [huse i e, (path i).incoming_nonneg e, (path i).outgoing_nonneg e]
      simpa [hzH, hzT] using hM
    · have hm : M e = z e := by
        dsimp [M]
        have hsum : (∑ i, (path i).removed e) = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (le_of_not_gt (fun hp => hR ⟨i, hp⟩))
            ((path i).removed_nonneg e)
        rw [hsum, sub_zero]
      rw [hm]
      constructor
      · by_cases hP : ∃ i, 0 < (path i).incoming e
        · obtain ⟨i, hi⟩ := hP
          rw [hHead e i ((path i).incoming_crosses e hi).2]
          linarith [huse i e, (path i).removed_nonneg e, (path i).outgoing_nonneg e]
        · have hzero : H e = 0 :=
            Finset.sum_eq_zero fun i _ => le_antisymm (le_of_not_gt (fun hp => hP ⟨i, hp⟩))
              ((path i).incoming_nonneg e)
          simpa [hzero] using hpos e
      · by_cases hP : ∃ i, 0 < (path i).outgoing e
        · obtain ⟨i, hi⟩ := hP
          rw [hTail e i (by simpa using ((path i).outgoing_crosses e hi).1)]
          linarith [huse i e, (path i).removed_nonneg e, (path i).incoming_nonneg e]
        · have hzero : T e = 0 :=
            Finset.sum_eq_zero fun i _ => le_antisymm (le_of_not_gt (fun hp => hP ⟨i, hp⟩))
              ((path i).outgoing_nonneg e)
          simpa [hzero] using hpos e
  have howner (e) (he : owner (K.head e) = none) : H e = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply le_antisymm _ ((path i).incoming_nonneg e)
    by_contra! hp
    have h := coverOwner_at disjoint ((path i).incoming_crosses e hp).2
    change coverOwner part (K.head e) = none at he
    rw [he] at h
    contradiction
  have towner (e) (he : owner (K.tail e) = none) : T e = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply le_antisymm _ ((path i).outgoing_nonneg e)
    by_contra! hp
    have h := coverOwner_at disjoint (show (K.tail e).1 ∈ part i from by
      simpa using ((path i).outgoing_crosses e hp).1)
    change coverOwner part (K.tail e) = none at he
    rw [he] at h
    contradiction
  have hin (i : I) (b : Bool) :
      (∑ e, if owner (K.head e) = some (i, b) then H e else 0) = entry i b := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ho : owner (K.head e) = some (i, b)
    · obtain ⟨hm, hL⟩ := coverOwner_mem ho
      simp [ho, hL, hHead e i hm]
    · by_cases hL : (K.head e).2 = b
      · have hz : (path i).incoming e = 0 := by
          apply le_antisymm _ ((path i).incoming_nonneg e)
          by_contra! hp
          exact ho (hL ▸ coverOwner_at disjoint ((path i).incoming_crosses e hp).2)
        simp [ho, hL, hz]
      · simp [ho, hL]
  have hout (i : I) (b : Bool) :
      (∑ e, if owner (K.tail e) = some (i, b) then T e else 0) = exit i b := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ho : owner (K.tail e) = some (i, b)
    · obtain ⟨hm, hL⟩ := coverOwner_mem ho
      simp [ho, hL, hTail e i hm]
    · by_cases hL : (K.tail e).2 = b
      · have hz : (path i).outgoing e = 0 := by
          apply le_antisymm _ ((path i).outgoing_nonneg e)
          by_contra! hp
          have hi : (K.tail e).1 ∈ part i := by simpa using ((path i).outgoing_crosses e hp).1
          exact ho (hL ▸ coverOwner_at disjoint hi)
        simp [ho, hL, hz]
      · simp [ho, hL]
  have hentryMass (i : I) : entry i false + entry i true = 1 / 2 := by
    rw [← (path i).incoming_mass]
    dsimp [entry]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by cases (K.head e).2 <;> simp
  have hexitMass (i : I) : exit i false + exit i true = 1 / 2 := by
    rw [← (path i).outgoing_mass]
    dsimp [exit]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by cases (K.tail e).2 <;> simp
  have hY : (K.coverRerouted owner).Balanced (coverReroutedFlow M T H down) := by
    apply K.coverRerouted_balanced owner M T H down howner towner
    · intro v
      have heq := hz v
      have hEq : (∑ i, (K.indegree (path i).removed v + K.indegree (path i).incoming v)) =
          ∑ i, (K.outdegree (path i).removed v + K.outdegree (path i).outgoing v) :=
        Finset.sum_congr rfl fun i _ => (path i).removal_balance v
      unfold indegree outdegree at hEq heq ⊢
      simp only [Finset.sum_add_distrib] at hEq
      dsimp only
      rw [endpoint_sum_sub K.head v M H, endpoint_sum_sub K.tail v M T]
      dsimp [M, H, T]
      rw [endpoint_sum_sub K.head v z (fun e => ∑ i, (path i).removed e),
        endpoint_sum_sub K.tail v z (fun e => ∑ i, (path i).removed e),
        endpoint_sum_parts K.head v (fun i => (path i).removed),
        endpoint_sum_parts K.head v (fun i => (path i).incoming),
        endpoint_sum_parts K.tail v (fun i => (path i).removed),
        endpoint_sum_parts K.tail v (fun i => (path i).outgoing)]
      linarith
    · intro i b
      rw [hin, hout]
      cases b
      · simp [down]
      · simp [down]
        linarith [hentryMass i, hexitMass i]
  refine ⟨down, hY, ?_, ?_, ?_⟩
  · rintro (⟨e, a, b⟩ | i)
    · exact endpointSplit_nonneg (hT e) (hH e) (hb e).2 (hb e).1 a b
    · exact hdown i
  · intro v
    rw [K.coverRerouted_old_indegree owner M T H down v howner]
    unfold indegree
    refine Finset.sum_le_sum fun e _ => ?_
    split
    · have hr : 0 ≤ ∑ i, (path i).removed e := Finset.sum_nonneg fun i _ => (path i).removed_nonneg e
      dsimp [M]
      linarith [hH e]
    · exact le_rfl
  · intro i
    have aux (b : Bool) : (K.coverRerouted owner).indegree (coverReroutedFlow M T H down)
        (.inr (i, b)) = entry i b + if b = false then down i else 0 := by
      rw [K.coverRerouted_aux_indegree, hin]
    have owner_of_flag (v : V × Bool) (flag b : Bool)
        (h : reroutedEndpoint owner v flag = .inr (i, b)) :
        flag = true ∧ v.1 ∈ part i ∧ v.2 = b := by
      cases flag
      · cases h
      · cases he : owner v with
        | none => simp [reroutedEndpoint, he] at h
        | some p =>
          have hp : p = (i, b) := by simpa [reroutedEndpoint, he] using h
          subst p
          exact ⟨rfl, coverOwner_mem he⟩
    rcases hshape i with he | he
    · have hz (e : E) (hh : (K.head e).2 = false) : (path i).incoming e = 0 := by
        unfold CoverPathFamily.incoming CoverCrossing.incoming
        rw [Finset.sum_eq_zero, zero_div]
        intro j _
        have hn : e ≠ ((path i).routes j).entry := fun h => by rw [h, he j] at hh; cases hh
        simp [hn]
      have h₀ : entry i false = 0 := by
        exact Finset.sum_eq_zero fun e _ => by split <;> simp_all
      have h₁ : entry i true = 1 / 2 := by linarith [hentryMass i]
      refine Or.inl ⟨by rw [aux]; simpa using h₁, ?_⟩
      rintro ⟨e, a, b⟩ h
      have ⟨hB, hm, hL⟩ := owner_of_flag (K.head e) b false h
      subst b
      have hH0 := (hHead e i hm).trans (hz e hL)
      change endpointSplit (M e) (T e) (H e) a true = 0
      rw [hH0]
      cases a <;> simp [endpointSplit, min_eq_right (hT e)]
    · have hz (e : E) (hh : (K.tail e).2 = true) : (path i).outgoing e = 0 := by
        unfold CoverPathFamily.outgoing CoverCrossing.outgoing
        rw [Finset.sum_eq_zero, zero_div]
        intro j _
        have hn : e ≠ ((path i).routes j).exit := fun h => by rw [h, he j] at hh; cases hh
        simp [hn]
      have h₀ : exit i true = 0 := by
        exact Finset.sum_eq_zero fun e _ => by split <;> simp_all
      have h₁ : exit i false = 1 / 2 := by linarith [hexitMass i]
      refine Or.inr ⟨by rw [aux]; simpa [down] using h₁, ?_⟩
      rintro ⟨e, a, b⟩ h
      have ⟨hA, hm, hL⟩ := owner_of_flag (K.tail e) a true h
      subst a
      have hT0 := (hTail e i hm).trans (hz e hL)
      change endpointSplit (M e) (T e) (H e) true b = 0
      rw [hT0]
      cases b <;> simp [endpointSplit, min_eq_left (hH e)]

end ATSP.Network
