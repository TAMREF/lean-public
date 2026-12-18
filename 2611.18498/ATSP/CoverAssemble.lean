import ATSP.CoverBranches
import ATSP.CoverContraction
import ATSP.CoverDegree
import ATSP.Components

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)

private noncomputable def coverCredit (x lo up : A → ℚ) (c : A → ℝ) :=
  cost c (fun a => (↑(x a - lo a - up a) : ℝ))

/-- The two layer flows prepared inside a single part. Its boundary
and switch flows are fixed, so the part can be assembled with the others. -/
structure CoverPartPlan (x f : A → ℚ) (c : A → ℝ) (Z W atom : Set V) where
  lower : A → ℚ
  upper : A → ℚ
  box : ∀ a, 0 ≤ lower a ∧ 0 ≤ upper a ∧ lower a + upper a ≤ x a
  boundary : ∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → lower a = f a ∧ upper a = x a - f a
  lowerBoundary : ∀ a, ¬(G.tail a ∈ atom ∧ G.head a ∈ atom) → lower a = f a
  lowerDiv : ∀ v, G.divergence (fun a => (lower a : ℝ)) v = G.divergence (fun a => (f a : ℝ)) v
  upperDiv : ∀ v, G.divergence (fun a => (upper a : ℝ)) v =
    G.divergence (fun a => (↑(x a - f a) : ℝ)) v
  decision :
    (lower = f ∧ G.CoverAcyclic upper W ∧
      ∃ v : V × Bool, v.1 ∈ W ∧ 1 / 2 ≤ G.coverSplit.indegree (G.splitWithUpper x lower upper) v) ∨
    ∃ region : Set V, region ⊆ W ∧
      (∀ v ∈ Z, v ∈ region → G.coverSplit.indegree (G.splitWithUpper x lower upper) (v, true) ≤ 1 / 2) ∧
      ∃ data : G.PricedCoverPaths region (G.splitWithUpper x lower upper) c (coverCredit x lower upper c),
        (region = W ∧ ∀ j, (G.coverSplit.head (data.paths.routes j).entry).2 = true) ∨
          (region = atom ∧ ∀ j, (G.coverSplit.tail (data.paths.routes j).exit).2 = false)

private theorem cover_part_plan (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (x f : A → ℚ) (c : A → ℝ) (rank : V → ℕ) (B Z W atom : Set V)
    (hx : G.Balanced x) (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (hW : W.Nonempty) (hWB : W ⊆ Bᶜ)
    (hAtom : atom.Nonempty) (hAtomW : atom ⊆ W)
    (hMin : ∀ S : Set V, S.Nonempty → S ⊆ W →
      G.incoming (fun a => (↑(x a - f a) : ℝ)) atom ≤
        G.incoming (fun a => (↑(x a - f a) : ℝ)) S)
    (hCut : ∀ S : Set V, S.Nonempty → S ⊆ W → 1 ≤ G.incoming (fun a => (x a : ℝ)) S)
    (hCost : ∀ a, G.tail a ∈ W → G.head a ∈ W → 0 ≤ c a) :
    Nonempty (G.CoverPartPlan x f c Z W atom) := by
  have hf0 (a : A) : 0 ≤ f a := by exact_mod_cast hf.nonneg a
  have gateUpper (lo p : A → ℚ)
      (hD : ∀ v, G.divergence (fun a => (lo a : ℝ)) v = G.divergence (fun a => (f a : ℝ)) v)
      (v : V) (hv : v ∉ B) (h : G.indegree (fun a => (p a : ℝ)) v ≤ 1 / 2) :
      G.coverSplit.indegree (G.splitWithUpper x lo p) (v, true) ≤ 1 / 2 := by
    rw [G.coverSplit_indegree]
    change G.indegree p v + max (G.indegree lo v - G.outdegree lo v) 0 ≤ 1 / 2
    have hd := hD v
    rw [G.rational_divergence, G.rational_divergence] at hd
    have hD' : G.outdegree lo v - G.indegree lo v = G.outdegree f v - G.indegree f v := by exact_mod_cast hd
    have he : G.indegree lo v - G.outdegree lo v = G.indegree f v - G.outdegree f v := by linarith
    rw [he, show max (G.indegree f v - G.outdegree f v) 0 = 0 from G.coverSplit_no_up x f rank B hf v hv, add_zero]
    have he : G.indegree (fun a => (p a : ℝ)) v = (↑(G.indegree p v) : ℝ) := by
      unfold indegree
      simp only [← Rat.coe_castHom, map_sum]
      exact Finset.sum_congr rfl fun a _ => by split <;> simp_all
    rw [he, show (1 / 2 : ℝ) = (↑(1 / 2 : ℚ) : ℝ) by norm_num] at h
    exact_mod_cast h
  rcases G.cover_part_branches lp maxflow x f c rank B Z W atom hx hf hW hWB hAtom hAtomW hMin hCut hCost with
    ⟨p, hp, hb, hd, hac, hForce⟩ | ⟨p, hp, hb, hd, hac, hSmall, hLow, data, hExit⟩ |
    ⟨p, hp, hb, hd, hCap, hLow, data, hEnter⟩
  · refine ⟨⟨f, p, fun a => ⟨hf0 a, (hp a).1, ?_⟩,
      fun a ha => ⟨rfl, hb a ha⟩, fun _ _ => rfl, fun _ => rfl, hd, Or.inl ⟨rfl, hac, hForce⟩⟩⟩
    linarith [(hp a).2]
  · let lo (a : A) := x a - p a
    have hLo (v : V) : G.divergence (fun a => (lo a : ℝ)) v = G.divergence (fun a => (f a : ℝ)) v := by
      rw [show (fun a => (lo a : ℝ)) = fun a => (x a : ℝ) - (p a : ℝ) from
        funext fun a => Rat.cast_sub .., G.divergence_sub, hd,
        show (fun a => (↑(x a - f a) : ℝ)) = fun a => (x a : ℝ) - (f a : ℝ) from
          funext fun a => Rat.cast_sub .., G.divergence_sub]
      ring
    have hEq : G.coverSplitFlow x lo = G.splitWithUpper x lo p := by
      funext e
      rcases e with ⟨a, b⟩ | ⟨v, b⟩
      · cases b
        · rfl
        · change x a - (x a - p a) = p a
          ring
      · cases b <;> rfl
    have hCredit : coverCredit x lo p c = 0 := by
      have he (a : A) : x a - lo a - p a = 0 := by dsimp [lo]; ring
      simp [coverCredit, cost, he]
    refine ⟨⟨lo, p, fun a => ⟨sub_nonneg.mpr (hp a).2, (hp a).1, ?_⟩, ?_, ?_, hLo, hd,
      Or.inr ⟨atom, hAtomW, ?_, ?_⟩⟩⟩
    · dsimp [lo]
      linarith
    · intro a ha
      have he := hb a (fun h => ha ⟨hAtomW h.1, hAtomW h.2⟩)
      refine ⟨?_, he⟩
      rw [show lo a = x a - p a from rfl, he]
      ring
    · intro a ha
      rw [show lo a = x a - p a from rfl, hb a ha]
      ring
    · intro v _ hv
      apply gateUpper lo p hLo v (hWB (hAtomW hv))
      have hEntry : G.incoming (fun a => (p a : ℝ)) atom =
          G.incoming (fun a => (↑(x a - f a) : ℝ)) atom := by
        unfold incoming
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases he : G.enters atom a
        · simp [he, hb a (fun h => he.1 h.1)]
        · simp [he]
      by_contra! hbig
      have hflow (w : V) (hw : w ∈ atom) :
          G.outdegree (fun a => (p a : ℝ)) w ≤ G.indegree (fun a => (p a : ℝ)) w := by
        have h := G.cover_upper_no_sources x f rank B hx hf w (hWB (hAtomW hw))
        have he := hd w
        unfold divergence at he
        linarith
      obtain ⟨a, ht, hpos, hh, hret⟩ := G.internal_cycle_of_excess_indegree
        (fun a => by exact_mod_cast (hp a).1) hv hflow ((hEntry.trans_lt hSmall).trans hbig)
      have htA : G.tail a ∈ atom := ht.symm ▸ hv
      exact hac a (by exact_mod_cast hpos) htA hh (ht.symm ▸ hret)
    · rw [hCredit, ← hEq]
      exact ⟨data, Or.inr ⟨rfl, hExit⟩⟩
  · refine ⟨⟨f, p, fun a => ⟨hf0 a, (hp a).1, ?_⟩, fun a ha => ⟨rfl, hb a ha⟩,
      fun _ _ => rfl, fun _ => rfl, hd, Or.inr ⟨W, Set.Subset.rfl,
        fun v hv hw => gateUpper f p (fun _ => rfl) v (hWB hw) (hCap v ⟨hv, hw⟩),
        data, Or.inl ⟨rfl, hEnter⟩⟩⟩⟩
    linarith [(hp a).2]

theorem splitWithUpper_cost (c : A → ℝ) (x lo up : A → ℚ) :
    cost (coverSplitCost c) (fun e => (G.splitWithUpper x lo up e : ℝ)) =
      cost c (fun a => (↑(lo a + up a) : ℝ)) := by
  unfold cost
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, splitWithUpper, coverSplitFlow, coverSplitCost,
    zero_mul, Finset.sum_const_zero, zero_add, Rat.cast_add, mul_add, add_comm]

end ATSP.Network

namespace ATSP.Network

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I] (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)

/-- The actual rounded circuit list and its restored counterpart.
The embedding of old split vertices is the identity, and all their
visits occur in order on the corresponding restored circuit. -/
structure RetainedCoverCircuits (part : I → Set V) (after : List G.coverSplit.Circuit) where
  repairs : Type
  finite : Fintype repairs
  region : repairs → Set V
  withinPart : ∀ j, ∃ i, region j ⊆ part i
  rounded : (L × Bool × Bool) ⊕ repairs → ℕ
  before : letI := finite
    List (G.coverSplit.coverRerouted (coverOwner region)).Circuit
  balanced : letI := finite
    (G.coverSplit.coverRerouted (coverOwner region)).Balanced rounded
  counts : rounded = (before.map Circuit.counts).sum
  port : (V × Bool) ⊕ (repairs × Bool) → V × Bool
  oldPort : ∀ v, port (.inl v) = v
  auxiliaryPort : ∀ j b, (port (.inr (j, b))).1 ∈ region j
  ordered : letI := finite
    List.Forall₂ (fun (P : (G.coverSplit.coverRerouted (coverOwner region)).Circuit)
        (Q : G.coverSplit.Circuit) => (P.2.vertexList.map port).Sublist Q.2.vertexList) before after
  trace : letI := finite
    G.CoverRepairTrace region rounded before after

/-- Restrictions on the layers of the restored split circuits.
An upward switch also requires an entering arc that can carry lower flow. -/
def CoverSplitAllowed (x : A → ℚ) (rank : V → ℕ) (B : Set V) :
    ((A × Bool) ⊕ (V × Bool)) → Prop
  | .inl (a, true) => rank (G.head a) ≤ rank (G.tail a) ∧
    (G.tail a ∈ B ∨ G.head a ∈ B → 0 < x a)
  | .inl (a, false) => rank (G.tail a) ≤ rank (G.head a) ∧
    (G.tail a ∈ B ∨ G.head a ∈ B → 0 < x a)
  | .inr (_, true) => True
  | .inr (v, false) => v ∈ B ∧ ∃ a, G.head a = v ∧ 0 < x a ∧ rank (G.tail a) ≤ rank (G.head a)

set_option maxHeartbeats 1000000 in
/-- Subtour cover, `cov:cover`. The construction uses the rational
linear programming, max-flow/min-cut, and bounded circulation
primitives. It returns the labelled multiset and the retained
circuits with all backbone visits in order. -/
theorem subtour_cover (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (rounding : BoundedCirculationRounding)
    (x witness : A → ℚ) (c : A → ℝ) (rank : V → ℕ) (B Z : Set V) (part : I → Set V)
    (hx : G.Balanced x)
    (hw : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (witness a : ℝ)))
    (hW : ∀ i, (part i).Nonempty) (hWB : ∀ i, part i ⊆ Bᶜ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hrank : ∀ i u v, u ∈ part i → v ∈ part i → rank u = rank v)
    (hCut : ∀ i S, S.Nonempty → S ⊆ part i → 1 ≤ G.incoming (fun a => (x a : ℝ)) S)
    (hZB : Z ⊆ Bᶜ)
    (hUnit : ∀ v ∈ Z, G.indegree x v = 1 ∧ G.outdegree x v = 1)
    (hCost : ∀ a, G.tail a ∉ B → G.head a ∉ B → 0 ≤ c a) :
    ∃ (F : A → ℕ) (C : List G.coverSplit.Circuit),
      G.Balanced F ∧ F = coverProjection (C.map Circuit.counts).sum ∧
      (∀ i, 0 < G.incoming F (part i)) ∧
      (∀ a, 0 < F a → (∀ v ∈ B, ¬ G.weakReach F (G.tail a) v) →
        rank (G.head a) = rank (G.tail a)) ∧
      (∀ v ∈ Z, G.indegree F v ≤ 4 ∧
        ((∀ w ∈ B, ¬ G.weakReach F v w) → G.indegree F v ≤ 2)) ∧
      multisetCost c F ≤ 2 * cost c (fun a => (x a : ℝ)) ∧
      Nonempty (G.RetainedCoverCircuits part C) ∧
      ∀ e, 0 < (C.map Circuit.counts).sum e → G.CoverSplitAllowed x rank B e := by
  classical
  obtain ⟨f, atom, hf, hfAc, hfMin, hAtom⟩ := G.cover_normalized_parts lp x witness rank B part
    hW hdisj hrank hw
  let g (a : A) := x a - f a
  let plan (i : I) : G.CoverPartPlan x f c Z (part i) (atom i) :=
    (G.cover_part_plan lp maxflow x f c rank B Z (part i) (atom i) hx hf (hW i) (hWB i)
      (hAtom i).1 (hAtom i).2.1 (by simpa only [Rat.cast_sub] using (hAtom i).2.2.1) (hCut i) (fun a ht hh => hCost a (hWB i ht) (hWB i hh))).some
  obtain ⟨lo, hloIn, hloOut, hloIncident, hloSum, hloDiv⟩ :=
    G.cover_join_internal part f (fun i => (plan i).lower) hdisj
      (fun i a ha => ((plan i).boundary a ha).1) (fun i => (plan i).lowerDiv)
  obtain ⟨up, hupIn, hupOut, hupIncident, hupSum, hupDiv⟩ :=
    G.cover_join_internal part g (fun i => (plan i).upper) hdisj
      (fun i a ha => ((plan i).boundary a ha).2) (fun i => (plan i).upperDiv)
  have hbox (a : A) : 0 ≤ lo a ∧ 0 ≤ up a ∧ lo a + up a ≤ x a := by
    by_cases hi : ∃ i, G.tail a ∈ part i ∧ G.head a ∈ part i
    · obtain ⟨i, ht, hh⟩ := hi
      rw [hloIn i a ht hh, hupIn i a ht hh]
      exact (plan i).box a
    · have he : ∀ i, ¬(G.tail a ∈ part i ∧ G.head a ∈ part i) := fun i h => hi ⟨i, h⟩
      rw [hloOut a he, hupOut a he]
      have hf0 : 0 ≤ f a := by exact_mod_cast hf.nonneg a
      have hfX : f a ≤ x a := by exact_mod_cast hf.le_flow a
      exact ⟨hf0, sub_nonneg.mpr hfX, by dsimp [g]; linarith⟩
  let z := G.splitWithUpper x lo up
  have hzBal : G.coverSplit.Balanced z := by
    apply G.splitWithUpper_balanced x lo up hx
    intro v
    rw [hupDiv v]
    simp only [g, Rat.cast_sub, G.divergence_sub, hloDiv v]
  have hz : ∀ e, 0 ≤ z e := G.splitWithUpper_nonneg x lo up
    (fun a => (hbox a).1) (fun a => (hbox a).2.1)
  let localZ (i : I) := G.splitWithUpper x (plan i).lower (plan i).upper
  have hZ (i : I) (e : L)
      (he : (G.coverSplit.tail e).1 ∈ part i ∨ (G.coverSplit.head e).1 ∈ part i) :
      z e = localZ i e := by
    rcases e with ⟨a, b⟩ | ⟨v, b⟩
    · change G.tail a ∈ part i ∨ G.head a ∈ part i at he
      cases b
      · exact hloIncident i a he
      · exact hupIncident i a he
    · have hEq : G.outdegree lo v - G.indegree lo v =
          G.outdegree (plan i).lower v - G.indegree (plan i).lower v := by
        have h := (hloDiv v).trans ((plan i).lowerDiv v).symm
        rw [G.rational_divergence, G.rational_divergence] at h
        exact_mod_cast h
      cases b
      · change max (G.indegree lo v - G.outdegree lo v) 0 =
          max (G.indegree (plan i).lower v - G.outdegree (plan i).lower v) 0
        have h : G.indegree lo v - G.outdegree lo v =
            G.indegree (plan i).lower v - G.outdegree (plan i).lower v := by linarith
        rw [h]
      · change max (G.outdegree lo v - G.indegree lo v) 0 =
          max (G.outdegree (plan i).lower v - G.indegree (plan i).lower v) 0
        rw [hEq]
  let credit (i : I) := coverCredit x (plan i).lower (plan i).upper c
  have hCredit (i : I) : 0 ≤ credit i := by
    unfold credit coverCredit cost
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases h : G.tail a ∈ part i ∧ G.head a ∈ part i
    · exact mul_nonneg (hCost a (hWB i h.1) (hWB i h.2))
        (Rat.cast_nonneg.mpr (by linarith [((plan i).box a).2.2]))
    · have he := (plan i).boundary a h
      have hz : x a - (plan i).lower a - (plan i).upper a = 0 := by rw [he.1, he.2]; ring
      simp [hz]
  have hzCredit : cost (coverSplitCost c) (fun e => (z e : ℝ)) =
      cost c (fun a => (x a : ℝ)) - ∑ i, credit i := by
    rw [G.splitWithUpper_cost]
    have hEq (a : A) : lo a + up a = x a - ∑ i, (x a - (plan i).lower a - (plan i).upper a) := by
      rw [hloSum a, hupSum a]
      have hh (s t : ℚ) : f a + s + (g a + t) = f a + g a + (s + t) := by ring
      rw [hh, ← Finset.sum_add_distrib]
      have he (i : I) : (plan i).lower a - f a + ((plan i).upper a - g a) =
          -(x a - (plan i).lower a - (plan i).upper a) := by dsimp [g]; ring
      simp_rw [he, Finset.sum_neg_distrib]
      dsimp [g]
      ring
    have hCast (a : A) : (↑(lo a + up a) : ℝ) = (x a : ℝ) -
        ∑ i, (↑(x a - (plan i).lower a - (plan i).upper a) : ℝ) := by
      rw [hEq a]
      simp only [← Rat.coe_castHom, map_sub, map_sum]
    unfold credit coverCredit cost
    simp only [hCast, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  let forced (i : I) : Prop := (plan i).lower = f ∧ G.CoverAcyclic (plan i).upper (part i) ∧
    ∃ v : V × Bool, v.1 ∈ part i ∧ 1 / 2 ≤ G.coverSplit.indegree (localZ i) v
  let J := {i : I // ¬ forced i}
  letI : Fintype J := inferInstanceAs (Fintype {i : I // ¬ forced i})
  have prep (i : J) : ∃ W, W ⊆ part i.1 ∧
    (∀ v ∈ Z, v ∈ W → G.coverSplit.indegree (localZ i.1) (v, true) ≤ 1 / 2) ∧ ∃ data : G.PricedCoverPaths W (localZ i.1) c (credit i.1),
      (W = part i.1 ∧ ∀ j, (G.coverSplit.head (data.paths.routes j).entry).2 = true) ∨
        (W = atom i.1 ∧ ∀ j, (G.coverSplit.tail (data.paths.routes j).exit).2 = false) :=
    ((plan i.1).decision).resolve_left i.2
  choose W hSub hCap data hMode using prep
  have hshape (i : J) : (∀ j, (G.coverSplit.head ((data i).paths.routes j).entry).2 = true) ∨
      (∀ j, (G.coverSplit.tail ((data i).paths.routes j).exit).2 = false) :=
    (hMode i).imp And.right And.right
  have hDisjointRepair (i j : J) (hne : i ≠ j) : Disjoint (W i) (W j) :=
    (hdisj i.1 j.1 (fun he => hne (Subtype.ext he))).mono (hSub i) (hSub j)
  have hUse (i : J) (e : L) :
      (data i).paths.removed e + (data i).paths.incoming e + (data i).paths.outgoing e ≤ z e := by
    by_cases hi : (G.coverSplit.tail e).1 ∈ part i.1 ∨ (G.coverSplit.head e).1 ∈ part i.1
    · rw [hZ i.1 e hi]
      exact (data i).capacity e
    · have hr : (data i).paths.removed e = 0 := by
        apply le_antisymm _ ((data i).paths.removed_nonneg e)
        by_contra! h
        exact hi (Or.inl (hSub i ((data i).paths.removed_internal e h).1))
      have ha : (data i).paths.incoming e = 0 := by
        apply le_antisymm _ ((data i).paths.incoming_nonneg e)
        by_contra! h
        exact hi (Or.inr (hSub i ((data i).paths.incoming_crosses e h).2))
      have hb : (data i).paths.outgoing e = 0 := by
        apply le_antisymm _ ((data i).paths.outgoing_nonneg e)
        by_contra! h
        have he := ((data i).paths.outgoing_crosses e h).1
        exact hi (Or.inl (hSub i (by simpa using he)))
      simpa [hr, ha, hb] using hz e
  let priceSum (i : J) :=
    (∑ j, ((data i).enterPrice (G.coverSplit.head ((data i).paths.routes j).entry).1 +
      (data i).exitPrice (G.coverSplit.tail ((data i).paths.routes j).exit).1)) /
      (2 * ((data i).paths.scale : ℝ))
  have hBudget : cost (coverSplitCost c) (fun e => (z e : ℝ)) +
      ∑ i : J, (priceSum i - cost (coverSplitCost c) (fun e => ((data i).paths.removed e : ℝ))) ≤
      cost c (fun a => (x a : ℝ)) := by
    rw [hzCredit]
    have hSum : (∑ i : J, (priceSum i - cost (coverSplitCost c) (fun e => ((data i).paths.removed e : ℝ)))) ≤
        ∑ i : J, credit i.1 :=
      Finset.sum_le_sum fun i _ => sub_le_iff_le_add.mpr (by
        rw [add_comm]
        exact (data i).price)
    have hSubsum : (∑ i : J, credit i.1) ≤ ∑ i : I, credit i := by
      have he := Fintype.sum_subtype_add_sum_subtype (fun i => ¬ forced i) credit
      have hn : 0 ≤ ∑ i : {i : I // ¬¬ forced i}, credit i.1 :=
        Finset.sum_nonneg fun i _ => hCredit i.1
      rw [← he]
      exact le_add_of_nonneg_right hn
    linarith [hSum.trans hSubsum]
  obtain ⟨Y, before, after, port, hY, hBefore, hAfter, hOrdered, hOld, hPort, hDegree, hGate, hSupport, hAux, hClean, hTrace, hAfterBal, hAfterCost⟩ :=
    G.round_restore_cover_paths rounding c z W hDisjointRepair (fun i => (data i).paths) hzBal hz hUse hshape
      (fun a ⟨i, hi⟩ ⟨j, hj⟩ => hCost a (hWB i.1 (hSub i hi)) (hWB j.1 (hSub j hj)))
      (fun i => (data i).enterPrice) (fun i => (data i).exitPrice) (fun i => (data i).repair)
      (cost c (fun a => (x a : ℝ))) hBudget
  let R := G.coverSplit.coverRerouted (coverOwner W)
  let q := collapseCoverAtoms atom
  have hCon := G.cover_atoms_contraction_acyclic x f rank B part atom hf hfMin hfAc hdisj
    (fun i => (hAtom i).1) (fun i => (hAtom i).2.1) hrank
    (fun i => (hAtom i).2.2.2.1) (fun i => (hAtom i).2.2.2.2)
  have hUnique {i j : I} {v : V} (hi : v ∈ part i) (hj : v ∈ part j) : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hdisj i j hn) hi hj
  have hQ (i : I) (v : V) : q v = .inl i ↔ v ∈ atom i := by
    refine ⟨collapse_inl, fun hv => ?_⟩
    change collapseCoverAtoms atom v = _
    unfold collapseCoverAtoms
    have he : ∃ j, v ∈ atom j := ⟨i, hv⟩
    rw [dif_pos he]
    exact congrArg Sum.inl (hUnique ((hAtom _).2.1 he.choose_spec) ((hAtom _).2.1 hv))
  have atomInRepair (i : J) : atom i.1 ⊆ W i := by
    rcases hMode i with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]
      exact (hAtom i.1).2.1
    · rw [he]
  have stableOutside (a : A)
      (ha : ∀ i, ¬(G.tail a ∈ atom i ∧ G.head a ∈ atom i)) : lo a = f a := by
    by_cases hi : ∃ i, G.tail a ∈ part i ∧ G.head a ∈ part i
    · obtain ⟨i, ht, hh⟩ := hi
      exact (hloIn i a ht hh).trans ((plan i).lowerBoundary a (ha i))
    · exact hloOut a (fun i h => hi ⟨i, h⟩)
  have stableQ (a : A) (ha : q (G.tail a) ≠ q (G.head a)) : lo a = f a :=
    stableOutside a (fun i h => ha (((hQ i _).2 h.1).trans ((hQ i _).2 h.2).symm))
  have stableOld (a : A) (ha : ∀ j, G.tail a ∉ W j) : lo a = f a := by
    by_cases hi : ∃ i, G.tail a ∈ part i ∧ G.head a ∈ part i
    · obtain ⟨i, ht, hh⟩ := hi
      rw [hloIn i a ht hh]
      by_cases hs : forced i
      · exact congrFun hs.1 a
      · exact (plan i).lowerBoundary a (fun h => ha ⟨i, hs⟩ (atomInRepair ⟨i, hs⟩ h.1))
    · exact hloOut a (fun i h => hi ⟨i, h⟩)
  have inFiber (u v : V) (he : q u = q v) : (∃ i, u ∈ W i) ↔ (∃ i, v ∈ W i) := by
    have hImp (u v : V) (he : q u = q v) (h : ∃ i, u ∈ W i) : ∃ i, v ∈ W i := by
      obtain ⟨j, hj⟩ := h
      cases hq : q u with
      | inr w =>
        have hv := collapse_inr (he.symm.trans hq)
        have hu := collapse_inr hq
        exact ⟨j, (hu.trans hv.symm) ▸ hj⟩
      | inl i =>
        have hu := (hQ i _).1 hq
        have hv := (hQ i _).1 (he.symm.trans hq)
        have hi : i = j.1 := hUnique ((hAtom i).2.1 hu) (hSub j hj)
        exact ⟨j, atomInRepair j (hi ▸ hv)⟩
    exact ⟨hImp u v he, hImp v u he.symm⟩
  have headPort (i : J) (e : L × Bool × Bool) (b : Bool) (he : 0 < Y (.inl e))
      (hh : R.head (.inl e) = .inr (i, b)) :
      G.coverSplit.enters (Prod.fst ⁻¹' W i) e.1 := by
    obtain ⟨entry, exit, b, d, _, _, _, _, ⟨j, hj⟩, _, hEnt, _⟩ := hAux i
    have heq := hEnt e _ he hh
    rw [heq, ← hj]
    exact ((data i).paths.routes j).enters
  have tailPort (i : J) (e : L × Bool × Bool) (b : Bool) (he : 0 < Y (.inl e))
      (hh : R.tail (.inl e) = .inr (i, b)) :
      G.coverSplit.enters (Prod.fst ⁻¹' W i)ᶜ e.1 := by
    obtain ⟨entry, exit, b, d, _, _, _, _, _, ⟨j, hj⟩, _, hEx⟩ := hAux i
    have heq := hEx e _ he hh
    rw [heq, ← hj]
    exact ((data i).paths.routes j).exits
  have hModeLower (i : J) : (∀ v, q v = .inl i.1 ↔ v ∈ W i) ∨
      ∀ e : L × Bool × Bool, R.head (.inl e) = .inr (i, false) → Y (.inl e) = 0 := by
    rcases hMode i with ⟨_, he⟩ | ⟨he, _⟩
    · refine Or.inr fun e h => Nat.eq_zero_of_not_pos fun hp => ?_
      obtain ⟨entry, exit, b, d, _, _, _, _, ⟨j, hj⟩, _, hEnt, _⟩ := hAux i
      have hEq := hEnt e false hp h
      have hColor := (coverOwner_mem (reroutedEndpoint_aux h)).2
      rw [hEq, ← hj, he j] at hColor
      cases hColor
    · exact Or.inl fun v => by rw [he]; exact hQ i.1 v
  have hNoLower := G.rounded_lower_no_circuit W q (fun i => .inl i.1) f lo Y hfAc hCon
    stableQ stableOld inFiber (fun a t b hp => hSupport (.inl (a, false), t, b) hp)
    hModeLower (fun i a t b hp => ⟨fun h => headPort i _ false hp h, fun h => tailPort i _ false hp h⟩) hClean
  have hUp (e : (L × Bool × Bool) ⊕ J) (he : 0 < Y e)
      (ht : coverLayer (R.tail e) = false) (hh : coverLayer (R.head e) = true) :
      ∃ v ∈ B, R.tail e = .inl (v, false) := by
    rcases e with ⟨e, t, h⟩ | i
    · change coverLayer (reroutedEndpoint (coverOwner W) (G.coverSplit.tail e) t) = false at ht
      change coverLayer (reroutedEndpoint (coverOwner W) (G.coverSplit.head e) h) = true at hh
      rw [rerouted_layer] at ht hh
      rcases e with ⟨a, b⟩ | ⟨v, b⟩
      · change b = false at ht
        change b = true at hh
        rw [ht] at hh
        cases hh
      · change b = false at ht
        subst b
        have hv : v ∈ B := by
          by_contra hn
          have hPos := hSupport (.inr (v, false), t, h) he
          have hd := hloDiv v
          rw [G.rational_divergence, G.rational_divergence] at hd
          have hd' : G.outdegree lo v - G.indegree lo v = G.outdegree f v - G.indegree f v := by
            exact_mod_cast hd
          have hEq : G.indegree lo v - G.outdegree lo v = G.indegree f v - G.outdegree f v := by linarith
          change 0 < max (G.indegree lo v - G.outdegree lo v) 0 at hPos
          rw [hEq] at hPos
          exact (G.coverSplit_no_up x f rank B hf v hn).not_gt hPos
        have hn : coverOwner W (v, false) = none := by
          cases he : coverOwner W (v, false) with
          | none => rfl
          | some p =>
            obtain ⟨i, b⟩ := p
            exact (hWB i.1 (hSub i (coverOwner_mem he).1) hv).elim
        exact ⟨v, hv, by cases t <;> simp [R, coverRerouted, reroutedEndpoint, coverSplit, hn]⟩
    · cases ht
  have positiveBefore (P : R.Circuit) (hP : P ∈ before) (e : _) (he : e ∈ P.2.arcs) :
      0 < Y e := by
    rw [hBefore]
    exact ((P.2.counts_pos e).2 he).trans_le (circuit_count_le hP e)
  have upperAway (P : R.Circuit) (hP : P ∈ before) (hne : P.2.arcs ≠ [])
      (hAway : ∀ v ∈ P.2.vertices, (port v).1 ∉ B) :
      ∀ v ∈ P.2.vertices, coverLayer v = true := by
    have heq := P.2.circuit_one_layer coverLayer (fun e he ht => by
      by_contra hhead
      have hh : coverLayer (R.head e) = true := Bool.eq_true_of_not_eq_false hhead
      obtain ⟨v, hv, h⟩ := hUp e (positiveBefore P hP e he) ht hh
      exact (hAway _ (P.2.endpoints_mem he).1) (by simpa [h, hOld] using hv))
    have hBase : coverLayer P.1 = true := by
      by_contra hn
      have hf : coverLayer P.1 = false := Bool.eq_false_iff.mpr hn
      exact hne (hNoLower P.1 P.2 (positiveBefore P hP) (fun v hv => (heq v hv).trans hf))
    exact fun v hv => (heq v hv).trans hBase
  have beforeArc (e : _) (he : 0 < Y e) : ∃ P ∈ before, e ∈ P.2.arcs := by
    rw [hBefore] at he
    exact circuit_of_positive before e he
  have mapMember (i : I) (v : V × Bool) (flag : Bool) :
      (port (reroutedEndpoint (coverOwner W) v flag)).1 ∈ part i ↔ v.1 ∈ part i := by
    cases he : reroutedEndpoint (coverOwner W) v flag with
    | inl u => rw [hOld, reroutedEndpoint_old he]
    | inr p =>
      obtain ⟨j, b⟩ := p
      have hv := hSub j (coverOwner_mem (reroutedEndpoint_aux he)).1
      have hp := hSub j (hPort j b)
      exact ⟨fun h => (hUnique h hp) ▸ hv, fun h => (hUnique h hv) ▸ hp⟩
  let F := coverProjection (after.map Circuit.counts).sum
  have hCross (i : I) : 0 < G.incoming F (part i) := by
    suffices ∃ P ∈ before, (∃ v ∈ P.2.vertices, (port v).1 ∈ part i) ∧
        (∃ v ∈ P.2.vertices, (port v).1 ∉ part i) by
      obtain ⟨P, hP, hIn, hOut⟩ := this
      exact G.restored_circuit_crossing R before after port hAfter (part i) P hP hIn hOut
    by_cases hForce : forced i
    · have hfCase := hForce
      obtain ⟨-, hpAc, v, hv, hvGate⟩ := hfCase
      have hvOut (j : J) : v.1 ∉ W j := by
        intro h
        have he := hUnique hv (hSub j h)
        exact j.2 (he ▸ hForce)
      have hDegEq : G.coverSplit.indegree z v = G.coverSplit.indegree (localZ i) v := by
        unfold indegree
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : G.coverSplit.head e = v
        · simp [he, hZ i e (Or.inr (he.symm ▸ hv))]
        · simp [he]
      have hPos : 0 < R.indegree Y (.inl v) := by
        have h := hGate v hvOut
        rw [hDegEq] at h
        have he : 1 ≤ ⌊2 * G.coverSplit.indegree (localZ i) v⌋₊ :=
          Nat.le_floor (by norm_num; linarith)
        exact he.trans h
      have hne : R.indegree Y (.inl v) ≠ 0 := Nat.ne_of_gt hPos
      obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hHead : R.head e = .inl v := by by_contra hn; exact he (if_neg hn)
      have hYe : 0 < Y e := Nat.pos_of_ne_zero (by simpa only [if_pos hHead] using he)
      obtain ⟨P, hP, hE⟩ := beforeArc e hYe
      refine ⟨P, hP, ⟨.inl v, hHead ▸ (P.2.endpoints_mem hE).2, by simpa [hOld] using hv⟩, ?_⟩
      by_contra! hNo
      have hAll (v : _) (hv : v ∈ P.2.vertices) : (port v).1 ∈ part i := hNo v hv
      have hneP : P.2.arcs ≠ [] := fun h => by rw [h] at hE; cases hE
      have hUpper := upperAway P hP hneP (fun v hv => hWB i (hAll v hv))
      have hAllOld (v : _) (hv : v ∈ P.2.vertices) :
          ∃ w ∈ part i, v = .inl (w, true) := by
        cases v with
        | inl p =>
          obtain ⟨w, b⟩ := p
          have hb : b = true := hUpper _ hv
          exact ⟨w, by simpa [hOld] using hAll _ hv, by rw [hb]⟩
        | inr p =>
          have hi := hUnique (hAll _ hv) (hSub p.1 (hPort p.1 p.2))
          exact (p.1.2 (hi ▸ hForce)).elim
      have hc := G.rounded_upper_confined_no_circuit W (part i) (plan i).upper Y hpAc
        (fun a t b ht hh hY => by
          have h := hSupport (.inl (a, true), t, b) hY
          rw [hZ i (.inl (a, true)) (Or.inr hh)] at h
          exact h) P.1 P.2 (positiveBefore P hP) hAllOld
      exact hneP hc
    · let j : J := ⟨i, hForce⟩
      obtain ⟨entry, exit, b, d, hE, hX, hHead, hTail, hERoute, hXRoute, _, _⟩ := hAux j
      rcases hMode j with ⟨hW, _⟩ | ⟨hW, hLower⟩
      · obtain ⟨P, hP, he⟩ := beforeArc (.inl entry) hE
        have hin : (port (.inr (j, b))).1 ∈ part i := hSub j (hPort j b)
        have hout : (port (R.tail (.inl entry))).1 ∉ part i := by
          intro hh
          have hp := (headPort j entry b hE hHead).1
          rw [hW] at hp
          exact hp ((mapMember i (G.coverSplit.tail entry.1) entry.2.1).1 hh)
        exact ⟨P, hP, ⟨.inr (j, b), hHead ▸ (P.2.endpoints_mem he).2, hin⟩,
          ⟨R.tail (.inl entry), (P.2.endpoints_mem he).1, hout⟩⟩
      · obtain ⟨P, hP, he⟩ := beforeArc (.inl exit) hX
        have hTailMem : (.inr (j, d) : _) ∈ P.2.vertices := hTail ▸ (P.2.endpoints_mem he).1
        refine ⟨P, hP, ⟨.inr (j, d), hTailMem, hSub j (hPort j d)⟩, ?_⟩
        by_contra! hNo
        have hneP : P.2.arcs ≠ [] := fun h => by rw [h] at he; cases he
        have hu := upperAway P hP hneP (fun v hv => hWB i (hNo v hv)) _ hTailMem
        have hd : d = true := hu
        obtain ⟨n, hn⟩ := hXRoute
        have he := (coverOwner_mem (reroutedEndpoint_aux hTail)).2
        rw [← hn, hLower n, hd] at he
        cases he
  obtain ⟨trace⟩ := hTrace
  let labels (e : (L × Bool × Bool) ⊕ J) :=
    if 0 < Y e then G.coverRepairLabels (coverOwner W) trace.entry trace.exit trace.repair e else []
  have joined {C : List R.Circuit} {D : List G.coverSplit.Circuit}
      (h₁ : List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
        Q.1 = port P.1 ∧ ∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) C D)
      (h₂ : List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
        Q.2.arcs = P.2.arcs.flatMap labels) C D) :
      List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
        (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧ Q.2.arcs = P.2.arcs.flatMap labels) C D := by
    induction h₁ with
    | nil => exact .nil
    | cons h _ ih =>
      cases h₂ with
      | cons he htail => exact .cons ⟨h.2, he⟩ (ih htail)
  have matched := joined hAfter trace.labels
  have matchOld {C : List R.Circuit} {D : List G.coverSplit.Circuit}
      (h : List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
        (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧ Q.2.arcs = P.2.arcs.flatMap labels) C D)
      (P : R.Circuit) (hp : P ∈ C) :
      ∃ Q ∈ D, (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧ Q.2.arcs = P.2.arcs.flatMap labels := by
    induction h with
    | nil => cases hp
    | cons h _ ih =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨Q, hQ, hr⟩ := ih hp
        exact ⟨Q, List.mem_cons_of_mem _ hQ, hr⟩
  have matchNew {C : List R.Circuit} {D : List G.coverSplit.Circuit}
      (h : List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
        (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧ Q.2.arcs = P.2.arcs.flatMap labels) C D)
      (Q : G.coverSplit.Circuit) (hq : Q ∈ D) :
      ∃ P ∈ C, (∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) ∧ Q.2.arcs = P.2.arcs.flatMap labels := by
    induction h with
    | nil => cases hq
    | cons h _ ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨P, hP, hr⟩ := ih hq
        exact ⟨P, List.mem_cons_of_mem _ hP, hr⟩
  have keepLabel (P : R.Circuit) (Q : G.coverSplit.Circuit)
      (hArcs : Q.2.arcs = P.2.arcs.flatMap labels) (e : L × Bool × Bool)
      (he : 0 < Y (.inl e)) (hIn : Sum.inl e ∈ P.2.arcs) : e.1 ∈ Q.2.arcs := by
    rw [hArcs, List.mem_flatMap]
    refine ⟨.inl e, hIn, ?_⟩
    rcases e with ⟨e, t, b⟩
    simp [labels, he, coverRepairLabels]
  have portRank (v : V × Bool) (flag : Bool) :
      rank (port (reroutedEndpoint (coverOwner W) v flag)).1 = rank v.1 := by
    cases he : reroutedEndpoint (coverOwner W) v flag with
    | inl u => rw [hOld, reroutedEndpoint_old he]
    | inr ib =>
      obtain ⟨i, b⟩ := ib
      exact hrank i.1 _ _ (hSub i (hPort i b)) (hSub i (coverOwner_mem (reroutedEndpoint_aux he)).1)
  have upperRank (a : A) (ha : 0 < up a) : rank (G.head a) ≤ rank (G.tail a) := by
    by_contra! hn
    have hi : ∀ i, ¬(G.tail a ∈ part i ∧ G.head a ∈ part i) := fun i h =>
      hn.ne (hrank i _ _ h.1 h.2)
    have he : x a = f a := by exact_mod_cast (hf.forward a hn).symm
    rw [hupOut a hi, show g a = x a - f a from rfl, he, sub_self] at ha
    exact (lt_irrefl 0) ha
  have allUpperFrom (P : R.Circuit) (hP : P ∈ before) (Q : G.coverSplit.Circuit) (hQ : Q ∈ after)
      (hkeep : ∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) (hne : P.2.arcs ≠ [])
      {u : V × Bool} (hu : u ∈ Q.2.vertices)
      (hAway : ∀ v ∈ B, ¬ G.weakReach F u.1 v) :
      ∀ w ∈ P.2.vertices, coverLayer w = true :=
    upperAway P hP hne (fun w hw hwB => hAway _ hwB (G.coverRestored_vertices_connected hQ hu (hkeep w hw)))
  have upperArcRank (P : R.Circuit) (hP : P ∈ before)
      (hUpper : ∀ w ∈ P.2.vertices, coverLayer w = true) (e : _) (he : e ∈ P.2.arcs) :
      rank (port (R.head e)).1 ≤ rank (port (R.tail e)).1 := by
    have ht := hUpper _ (P.2.endpoints_mem he).1
    have hh := hUpper _ (P.2.endpoints_mem he).2
    rcases e with ⟨e, t, b⟩ | i
    · change coverLayer (reroutedEndpoint (coverOwner W) (G.coverSplit.tail e) t) = true at ht
      change coverLayer (reroutedEndpoint (coverOwner W) (G.coverSplit.head e) b) = true at hh
      rw [rerouted_layer] at ht hh
      change rank (port (reroutedEndpoint (coverOwner W) (G.coverSplit.head e) b)).1 ≤
        rank (port (reroutedEndpoint (coverOwner W) (G.coverSplit.tail e) t)).1
      rw [portRank, portRank]
      rcases e with ⟨a, d⟩ | ⟨v, d⟩
      · change d = true at ht
        subst d
        exact upperRank a (hSupport (.inl (a, true), t, b) (positiveBefore P hP _ he))
      · exact le_rfl
    · cases hh
  have hLocal (a : A) (ha : 0 < F a) (hAway : ∀ v ∈ B, ¬ G.weakReach F (G.tail a) v) :
      rank (G.head a) = rank (G.tail a) := by
    have hOne : ∃ b : Bool, 0 < (after.map Circuit.counts).sum (.inl (a, b)) := by
      unfold F coverProjection at ha
      by_contra! hn
      have h₀ := hn false
      have h₁ := hn true
      omega
    obtain ⟨b, hb⟩ := hOne
    obtain ⟨Q, hQ, hArc⟩ := circuit_of_positive after (.inl (a, b)) hb
    obtain ⟨P, hP, hkeep, hArcs⟩ := matchNew matched Q hQ
    rw [hArcs, List.mem_flatMap] at hArc
    obtain ⟨e, he, hLabel⟩ := hArc
    have hePos := positiveBefore P hP e he
    have hneP : P.2.arcs ≠ [] := fun h => by rw [h] at he; cases he
    rcases e with ⟨e, t, d⟩ | i
    · change Sum.inl (a, b) ∈
        (if 0 < Y (.inl (e, t, d)) then G.coverRepairLabels (coverOwner W) trace.entry trace.exit trace.repair
          (.inl (e, t, d)) else []) at hLabel
      simp only [if_pos hePos, coverRepairLabels, List.mem_append, List.mem_singleton] at hLabel
      rcases hLabel with hInner | hEq
      · cases h : reroutedEndpoint (coverOwner W) (G.coverSplit.tail e) t with
        | inl u => simp [h] at hInner
        | inr ib =>
          obtain ⟨i, layer⟩ := ib
          rw [h] at hInner
          obtain ⟨d, hd, hEq⟩ := List.mem_map.mp hInner
          have heq : d = a := congrArg Prod.fst (Sum.inl.inj hEq)
          subst d
          have hh := (trace.repair i).endpoints_mem hd
          exact hrank i.1 _ _ (hSub i (trace.inside i hh.2)) (hSub i (trace.inside i hh.1))
      · subst e
        have hPresent := keepLabel P Q hArcs (.inl (a, b), t, d) hePos he
        have hUpper := allUpperFrom P hP Q hQ hkeep hneP (Q.2.endpoints_mem hPresent).1 hAway
        have heq := P.2.order_on_arc_of_closed (fun v => (show ℕᵒᵈ from rank (port v).1))
          (upperArcRank P hP hUpper) _ he
        change rank (port (reroutedEndpoint (coverOwner W) (G.coverSplit.tail (.inl (a, b))) t)).1 =
          rank (port (reroutedEndpoint (coverOwner W) (G.coverSplit.head (.inl (a, b))) d)).1 at heq
        rw [portRank, portRank] at heq
        exact heq.symm
    · simp [labels, hePos, coverRepairLabels] at hLabel
  have lowerArrivalsZero (v : V) (hAway : ∀ w ∈ B, ¬ G.weakReach F v w) :
      G.oldCoverArrivals W Y v false = 0 := by
    unfold oldCoverArrivals
    apply Finset.sum_eq_zero
    intro e _
    rcases e with ⟨e, t, b⟩ | i
    · rcases e with ⟨a, d⟩ | ⟨u, d⟩
      · by_cases hh : R.head (.inl (.inl (a, d), t, b)) = .inl (v, false)
        · have hzero : Y (.inl (.inl (a, d), t, b)) = 0 := by
            apply Nat.eq_zero_of_not_pos
            intro hp
            obtain ⟨P, hP, he⟩ := beforeArc _ hp
            obtain ⟨Q, hQ, hkeep, hArcs⟩ := matchOld matched P hP
            have hHead : G.coverSplit.head (.inl (a, d)) = (v, false) := reroutedEndpoint_old hh
            have hMem := keepLabel P Q hArcs (.inl (a, d), t, b) hp he
            have hv : (v, false) ∈ Q.2.vertices := hHead ▸ (Q.2.endpoints_mem hMem).2
            have hneP : P.2.arcs ≠ [] := fun h => by rw [h] at he; cases he
            have hU := allUpperFrom P hP Q hQ hkeep hneP hv hAway _ (P.2.endpoints_mem he).2
            rw [hh] at hU
            cases hU
          simp [hzero]
        · simp [R, hh]
      · simp
    · simp
  have hUpZero (v : V) (hv : v ∉ B) : z (.inr (v, false)) = 0 := by
    have h := hloDiv v
    rw [G.rational_divergence, G.rational_divergence] at h
    have he : G.outdegree lo v - G.indegree lo v = G.outdegree f v - G.indegree f v := by exact_mod_cast h
    change max (G.indegree lo v - G.outdegree lo v) 0 = 0
    rw [show G.indegree lo v - G.outdegree lo v = G.indegree f v - G.outdegree f v by linarith]
    exact G.coverSplit_no_up x f rank B hf v hv
  have upDegree (v : V) (hv : v ∉ B) :
      G.coverSplit.indegree z (v, true) = G.indegree up v := by
    rw [G.coverSplit_indegree, Bool.not_true, hUpZero v hv, add_zero]
    rfl
  have lowDegree (v : V) (hv : v ∉ B) :
      G.coverSplit.indegree z (v, false) = G.outdegree lo v := by
    rw [hzBal (v, false), G.coverSplit_outdegree, hUpZero v hv, add_zero]
    rfl
  have hDegreeBound (v : V) (hv : v ∈ Z) :
      G.indegree F v ≤ 4 ∧ ((∀ w ∈ B, ¬ G.weakReach F v w) → G.indegree F v ≤ 2) := by
    have hOldDeg (b : Bool) : G.oldCoverArrivals W Y v b ≤ ⌈2 * G.coverSplit.indegree z (v, b)⌉₊ :=
      (G.oldCoverArrivals_le W Y v b).trans (hDegree (v, b))
    have hUpCap : G.coverSplit.indegree z (v, true) ≤ 1 := by
      rw [upDegree v (hZB hv), ← (hUnit v hv).1]
      unfold indegree
      refine Finset.sum_le_sum fun a _ => ?_
      split
      · linarith [(hbox a).1, (hbox a).2.2]
      · exact le_rfl
    have hLoCap : G.coverSplit.indegree z (v, false) ≤ 1 := by
      rw [lowDegree v (hZB hv), ← (hUnit v hv).2]
      unfold outdegree
      refine Finset.sum_le_sum fun a _ => ?_
      split
      · linarith [(hbox a).2.1, (hbox a).2.2]
      · exact le_rfl
    have hOldLo : G.oldCoverArrivals W Y v false ≤ 2 :=
      (hOldDeg false).trans (Nat.ceil_le.mpr (by norm_num; linarith))
    have hD := G.repaired_indegree_le W Y before after hBefore trace v
    change G.indegree F v ≤ _ at hD
    by_cases hIn : ∃ i, v ∈ W i
    · obtain ⟨i, hi⟩ := hIn
      have hg : G.coverSplit.indegree z (v, true) =
          G.coverSplit.indegree (localZ i.1) (v, true) := by
        unfold indegree
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : G.coverSplit.head e = (v, true)
        · have h := hZ i.1 e (Or.inr (he.symm ▸ hSub i hi))
          simp [he, h]
        · simp [he]
      have hOldUp : G.oldCoverArrivals W Y v true ≤ 1 :=
        (hOldDeg true).trans (Nat.ceil_le.mpr (by rw [hg]; norm_num; linarith [hCap i v hv hi]))
      have hs : (∑ j, if v ∈ W j then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hj
          have hn : v ∉ W j := fun hj' => Set.disjoint_left.mp (hDisjointRepair i j (Ne.symm hj)) hi hj'
          simp [hn]
        · simp
      rw [hs] at hD
      refine ⟨by omega, fun h => ?_⟩
      have hzero := lowerArrivalsZero v h
      omega
    · have hs : (∑ j, if v ∈ W j then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (fun hj => hIn ⟨j, hj⟩)
      have hOldUp : G.oldCoverArrivals W Y v true ≤ 2 :=
        (hOldDeg true).trans (Nat.ceil_le.mpr (by norm_num; linarith))
      rw [hs] at hD
      refine ⟨by omega, fun h => ?_⟩
      have hzero := lowerArrivalsZero v h
      omega
  have oldSplitAllowed (e : L) (he : 0 < z e) : G.CoverSplitAllowed x rank B e := by
    rcases e with ⟨a, b⟩ | ⟨v, b⟩
    · cases b
      · refine ⟨?_, fun _ => ?_⟩
        · by_contra! hn
          have h := hloOut a (fun i ha => hn.ne' (hrank i _ _ ha.1 ha.2))
          have hf₀ : f a = 0 := by exact_mod_cast hf.backward a hn
          change 0 < lo a at he
          rw [h, hf₀] at he
          exact (lt_irrefl 0) he
        · change 0 < lo a at he
          linarith [(hbox a).2.2, (hbox a).2.1]
      · refine ⟨upperRank a he, fun _ => ?_⟩
        change 0 < up a at he
        linarith [(hbox a).2.2, (hbox a).1]
    · cases b
      · change v ∈ B ∧ ∃ a, G.head a = v ∧ 0 < x a ∧ rank (G.tail a) ≤ rank (G.head a)
        have hv : v ∈ B := by
          by_contra hn
          exact (hUpZero v hn).not_gt he
        refine ⟨hv, ?_⟩
        by_contra! hn
        have hzero : G.indegree lo v = 0 := by
          unfold indegree
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases hh : G.head a = v
          · have ha := hloOut a (fun i h => hWB i (hh ▸ h.2) hv)
            by_cases hp : 0 < x a
            · have hf₀ : f a = 0 := by exact_mod_cast hf.backward a (hn a hh hp)
              simp only [if_pos hh, ha, hf₀]
            · have hzero : lo a = 0 := by linarith [(hbox a).1, (hbox a).2.1, (hbox a).2.2]
              simp only [if_pos hh, hzero]
          · simp only [if_neg hh]
        have hout : 0 ≤ G.outdegree lo v := by
          unfold outdegree
          refine Finset.sum_nonneg fun a _ => ?_
          split
          · exact (hbox a).1
          · exact le_rfl
        change 0 < max (G.indegree lo v - G.outdegree lo v) 0 at he
        rw [hzero, zero_sub, max_eq_right (neg_nonpos.mpr hout)] at he
        exact (lt_irrefl 0) he
      · trivial
  have hSplitAllowed (e : L) (he : 0 < (after.map Circuit.counts).sum e) :
      G.CoverSplitAllowed x rank B e := by
    obtain ⟨Q, hQ, hArc⟩ := circuit_of_positive after e he
    obtain ⟨P, hP, -, hArcs⟩ := matchNew matched Q hQ
    rw [hArcs, List.mem_flatMap] at hArc
    obtain ⟨label, hLabel, hMem⟩ := hArc
    have hPos := positiveBefore P hP label hLabel
    rcases label with ⟨a, t, b⟩ | i
    · change e ∈ (if 0 < Y (.inl (a, t, b)) then
        G.coverRepairLabels (coverOwner W) trace.entry trace.exit trace.repair (.inl (a, t, b)) else []) at hMem
      simp only [if_pos hPos, coverRepairLabels, List.mem_append, List.mem_singleton] at hMem
      rcases hMem with hMem | he
      · cases h : reroutedEndpoint (coverOwner W) (G.coverSplit.tail a) t with
        | inl u => simp [h] at hMem
        | inr ib =>
          obtain ⟨i, layer⟩ := ib
          rw [h] at hMem
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hMem
          have h := (trace.repair i).endpoints_mem ha
          have heq := hrank i.1 _ _ (hSub i (trace.inside i h.1)) (hSub i (trace.inside i h.2))
          have hn (hB : G.tail a ∈ B ∨ G.head a ∈ B) : False :=
            hB.elim (hWB i.1 (hSub i (trace.inside i h.1)))
              (hWB i.1 (hSub i (trace.inside i h.2)))
          cases layer
          · exact ⟨heq.le, fun hB => (hn hB).elim⟩
          · exact ⟨heq.ge, fun hB => (hn hB).elim⟩
      · subst e
        exact oldSplitAllowed _ (hSupport _ hPos)
    · have he : e = .inr ((G.coverSplit.head (trace.entry i).1).1, true) := by
        simpa [labels, hPos, coverRepairLabels] using hMem
      subst e
      trivial
  refine ⟨F, after, G.coverSplit_project_balanced _ hAfterBal, rfl, hCross, hLocal, hDegreeBound, ?_, ?_, hSplitAllowed⟩
  · change multisetCost c (fun a => (after.map Circuit.counts).sum (.inl (a, false)) +
      (after.map Circuit.counts).sum (.inl (a, true))) ≤ _
    rw [← coverSplit_project_cost]
    exact hAfterCost
  · exact ⟨⟨J, inferInstance, W, fun j => ⟨j.1, hSub j⟩, Y, before, hY, hBefore,
      port, hOld, hPort, hOrdered, trace⟩⟩

end ATSP.Network
