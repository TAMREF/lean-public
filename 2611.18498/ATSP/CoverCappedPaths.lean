import ATSP.CoverDetours
import ATSP.CoverPorts
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

private theorem label_of_sum_one (f : V → ℕ) (h : ∑ v, f v = 1) :
    ∃ w, ∀ v, f v = if w = v then 1 else 0 := by
  classical
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne (by decide))
  have hw1 : f w = 1 := by
    have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    rw [h] at hle
    omega
  refine ⟨w, fun v => ?_⟩
  by_cases he : w = v
  · simpa [← he] using hw1
  · rw [if_neg he]
    have hle : f w + f v ≤ 1 := calc
      _ = ∑ u ∈ {w, v}, f u := (Finset.sum_pair he).symm
      _ ≤ ∑ u, f u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
      _ = 1 := h
    omega

/-- Pair the actual paths by the label of their switch. The bijection
between their occurrences preserves the total use of every arc. -/
theorem capped_paired_paths (maxflow : CoverMaxFlow)
    (z : (A × Bool) ⊕ (V × Bool) → ℚ) (k : A → ℚ)
    (W : Set V) (hub : V) (hhub : hub ∈ W)
    (hz : ∀ e, 0 ≤ z e) (hk : ∀ a, 0 ≤ k a)
    (hzBal : G.coverSplit.Balanced z) (hkBal : G.Balanced k)
    (hkint : ∀ a, 0 < k a → G.tail a ∈ W ∧ G.head a ∈ W)
    (hcut : ∀ S T : Set V, hub ∈ S → S ⊆ T → T ⊆ W →
      1 / 2 ≤ G.incoming k S + G.incoming (fun a => z (.inl (a, true))) T) :
    let K := G.cappedNetwork W
    ∃ (scale : ℕ) (alpha : V → ℚ) (switch : Fin scale → V)
      (P : Fin scale → K.Walk (.inl none) (.inr hub))
      (Q : Fin scale → K.Walk (.inr hub) (.inl none)),
      0 < scale ∧ (∀ j, switch j ∈ W) ∧
      (∀ j, (P j).vertexList.Nodup ∧ (Q j).vertexList.Nodup) ∧
      (∀ j v, (P j).counts (.inr (.inr (v, false))) = 0 ∧
        (Q j).counts (.inr (.inr (v, true))) = 0 ∧
        (P j).counts (.inr (.inr (v, true))) = (if switch j = v then 1 else 0) ∧
        (Q j).counts (.inr (.inr (v, false))) = (if switch j = v then 1 else 0)) ∧
      ∀ e, (∑ j, (((P j).counts e : ℚ) + ((Q j).counts e : ℚ))) ≤
        (2 * (scale : ℚ)) * cappedNetworkFlow z k alpha alpha e := by
  classical
  let K := G.cappedNetwork W
  obtain ⟨scale, alpha, forward, backward, hs, hF, hB, hαOut, hFs, hBs, hZero, hOneF, hOneB, hEq, hUse⟩ :=
    G.capped_half_paths maxflow z k W hub hhub hz hk hzBal hkBal hkint hcut
  let P (j : Fin forward.length) := forward.get j
  let Q (j : Fin backward.length) := backward.get j
  choose fp hfp using fun j : Fin forward.length =>
    label_of_sum_one (fun v => (P j).counts (.inr (.inr (v, true))))
      (hOneF _ (List.get_mem _ _))
  choose fq hfq using fun j : Fin backward.length =>
    label_of_sum_one (fun v => (Q j).counts (.inr (.inr (v, false))))
      (hOneB _ (List.get_mem _ _))
  have hcards (v : V) : Fintype.card {j // fp j = v} = Fintype.card {j // fq j = v} := by
    have he := hEq v
    change K.pathUsage forward (.inr (.inr (v, true))) =
      K.pathUsage backward (.inr (.inr (v, false))) at he
    rw [K.pathUsage_eq_sum_get, K.pathUsage_eq_sum_get] at he
    change (∑ j, (P j).counts (.inr (.inr (v, true)))) =
      ∑ j, (Q j).counts (.inr (.inr (v, false))) at he
    simp_rw [hfp, hfq] at he
    rw [Finset.sum_boole, Finset.sum_boole] at he
    simp only [Fintype.card_subtype]
    exact_mod_cast he
  let pair := Equiv.ofFiberEquiv (fun v => Fintype.equivOfCardEq (hcards v))
  have hpairs (j) : fq (pair j) = fp j :=
    Equiv.ofFiberEquiv_map (fun v => Fintype.equivOfCardEq (hcards v)) j
  let a := (Fin.castOrderIso hF.symm).toEquiv
  let b := a.trans pair
  refine ⟨scale, alpha, fp ∘ a, P ∘ a, Q ∘ b, hs, ?_, ?_, ?_, ?_⟩
  · intro j
    by_contra hn
    have he := hfp (a j) (fp (a j))
    have hle : (P (a j)).counts (.inr (.inr (fp (a j), true))) ≤
        K.pathUsage forward (.inr (.inr (fp (a j), true))) :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem forward _))
    have hh := (hZero (fp (a j))).2.2.1
    change fp (a j) ∉ W at hn
    rw [hαOut _ hn, mul_zero] at hh
    have hz : K.pathUsage forward (.inr (.inr (fp (a j), true))) ≤ 0 := by exact_mod_cast hh
    simp at he
    omega
  · intro j
    exact ⟨hFs _ (List.get_mem _ _), hBs _ (List.get_mem _ _)⟩
  · intro j v
    have zero {s t} (L : List (K.Walk s t)) (i : Fin L.length) (e)
        (h : K.pathUsage L e = 0) : (L.get i).counts e = 0 := by
      have hl : (L.get i).counts e ≤ K.pathUsage L e :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem L i))
      omega
    refine ⟨zero forward (a j) _ (hZero v).1, zero backward (b j) _ (hZero v).2.1,
      hfp _ v, ?_⟩
    change (Q (pair (a j))).counts _ = (if fp (a j) = v then 1 else 0)
    rw [hfq, hpairs]
  · intro e
    rw [Finset.sum_add_distrib]
    change (∑ j, ((P (a j)).counts e : ℚ)) + (∑ j, ((Q (b j)).counts e : ℚ)) ≤ _
    rw [a.sum_comp (fun j => ((P j).counts e : ℚ)), b.sum_comp (fun j => ((Q j).counts e : ℚ)),
      ← Nat.cast_sum, ← Nat.cast_sum, ← K.pathUsage_eq_sum_get, ← K.pathUsage_eq_sum_get]
    exact hUse e

end ATSP.Network

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

omit [Fintype V] [Fintype A] in
private theorem capped_base_walk (W : Set V) {u v : Option (V × Bool) ⊕ V}
    (P : (G.cappedNetwork W).Walk u v)
    (hno : ∀ w b, Sum.inr (.inr (w, b)) ∉ P.arcs)
    {s t : Option (V × Bool)} (hs : u = .inl s) (ht : v = .inl t) :
    ∃ Q : (G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)).Walk s t,
      Q.arcs.map Sum.inl = P.arcs ∧ Q.vertexList.map Sum.inl = P.vertexList := by
  induction P generalizing s t with
  | nil u =>
    have he := Sum.inl.inj (hs.symm.trans ht)
    subst t
    exact ⟨.nil _, rfl, by simp [Walk.vertexList, hs]⟩
  | cons e P ih =>
    rcases e with a | a | ⟨w, b⟩
    · have htail : (G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)).tail a = s :=
        Sum.inl.inj hs
      subst s
      obtain ⟨Q, hQ, hv⟩ := ih
        (fun w b hn => hno w b (List.mem_cons_of_mem _ hn)) rfl ht
      exact ⟨.cons a Q, by simp [Walk.arcs, hQ], by simp [Walk.vertexList, hv, cappedNetwork]⟩
    · cases hs
    · exact (hno w b List.mem_cons_self).elim

omit [Fintype V] [Fintype A] in
private theorem capped_detour_walk (W : Set V) {u v : Option (V × Bool) ⊕ V}
    (P : (G.cappedNetwork W).Walk u v)
    (hno : ∀ w b, Sum.inr (.inr (w, b)) ∉ P.arcs)
    {s t : V} (hs : u = .inr s) (ht : v = .inr t) :
    ∃ Q : G.Walk s t,
      Q.arcs.map (fun a => Sum.inr (.inl a)) = P.arcs ∧
      Q.vertexList.map Sum.inr = P.vertexList := by
  induction P generalizing s t with
  | nil u =>
    have he := Sum.inr.inj (hs.symm.trans ht)
    subst t
    exact ⟨.nil _, rfl, by simp [Walk.vertexList, hs]⟩
  | cons e P ih =>
    rcases e with a | a | ⟨w, b⟩
    · cases hs
    · have htail : G.tail a = s := Sum.inr.inj hs
      subst s
      obtain ⟨Q, hQ, hv⟩ := ih
        (fun w b hn => hno w b (List.mem_cons_of_mem _ hn)) rfl ht
      exact ⟨.cons a Q, by simp [Walk.arcs, hQ], by simp [Walk.vertexList, hv, cappedNetwork]⟩
    · exact (hno w b List.mem_cons_self).elim

omit [Fintype V] [Fintype A] in
private theorem capped_no_other_switch (W : Set V) {u v s t : Option (V × Bool) ⊕ V}
    (P : (G.cappedNetwork W).Walk u v) (L : (G.cappedNetwork W).Walk u s)
    (R : (G.cappedNetwork W).Walk t v) (w : V) (b : Bool)
    (h : P.arcs = L.arcs ++ Sum.inr (.inr (w, b)) :: R.arcs)
    (hOne : ∀ x, P.counts (.inr (.inr (x, b))) = if w = x then 1 else 0)
    (hZero : ∀ x, P.counts (.inr (.inr (x, !b))) = 0) :
    (∀ x d, Sum.inr (.inr (x, d)) ∉ L.arcs) ∧
      (∀ x d, Sum.inr (.inr (x, d)) ∉ R.arcs) := by
  classical
  have zero (x : V) (d : Bool) :
      L.counts (.inr (.inr (x, d))) + R.counts (.inr (.inr (x, d))) = 0 := by
    have he : P.counts (.inr (.inr (x, d))) =
        L.counts (.inr (.inr (x, d))) + R.counts (.inr (.inr (x, d))) +
          (if w = x ∧ b = d then 1 else 0) := by
      simp only [Walk.counts, h, List.count_append, List.count_cons,
        beq_iff_eq, Sum.inr.injEq, Prod.mk.injEq]
      omega
    cases b <;> cases d
    · have hh := hOne x
      simp only [and_true] at he
      omega
    · have hh := hZero x
      simp at he
      change P.counts (.inr (.inr (x, true))) = 0 at hh
      omega
    · have hh := hZero x
      simp at he
      change P.counts (.inr (.inr (x, false))) = 0 at hh
      omega
    · have hh := hOne x
      simp only [and_true] at he
      omega
  refine ⟨fun x d hm => ?_, fun x d hm => ?_⟩
  · have hp := (L.counts_pos _).2 hm
    have hz := zero x d
    omega
  · have hp := (R.counts_pos _).2 hm
    have hz := zero x d
    omega

omit [Fintype V] [Fintype A] in
/-- At a matched switch, the upper prefix and its completion form
one base walk. The two detour pieces form a closed walk through the
hub and use only labels from the detour layer. -/
theorem capped_path_fragments (W : Set V) (w hub : V)
    (P : (G.cappedNetwork W).Walk (.inl none) (.inr hub))
    (Q : (G.cappedNetwork W).Walk (.inr hub) (.inl none))
    (hP : P.vertexList.Nodup) (hQ : Q.vertexList.Nodup)
    (h : ∀ v, P.counts (.inr (.inr (v, false))) = 0 ∧ Q.counts (.inr (.inr (v, true))) = 0 ∧
      P.counts (.inr (.inr (v, true))) = (if w = v then 1 else 0) ∧
      Q.counts (.inr (.inr (v, false))) = (if w = v then 1 else 0)) :
    let K := G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)
    ∃ (pre : K.Walk none (some (w, true))) (post : K.Walk (some (w, true)) none)
      (toHub : G.Walk w hub) (fromHub : G.Walk hub w),
      pre.vertexList.Nodup ∧ post.vertexList.Nodup ∧
      P.arcs = pre.arcs.map Sum.inl ++
        Sum.inr (.inr (w, true)) :: toHub.arcs.map (fun a => Sum.inr (.inl a)) ∧
      Q.arcs = fromHub.arcs.map (fun a => Sum.inr (.inl a)) ++
        Sum.inr (.inr (w, false)) :: post.arcs.map Sum.inl := by
  have pMem : Sum.inr (.inr (w, true)) ∈ P.arcs := (P.counts_pos _).1 (by simp [(h w).2.2.1])
  have qMem : Sum.inr (.inr (w, false)) ∈ Q.arcs := (Q.counts_pos _).1 (by simp [(h w).2.2.2])
  obtain ⟨p₁, p₂, hp, hvp⟩ := P.cut_at_arc pMem
  obtain ⟨q₁, q₂, hq, hvq⟩ := Q.cut_at_arc qMem
  obtain ⟨hp₁, hp₂⟩ := G.capped_no_other_switch W P p₁ p₂ w true hp
    (fun v => (h v).2.2.1) (fun v => (h v).1)
  obtain ⟨hq₁, hq₂⟩ := G.capped_no_other_switch W Q q₁ q₂ w false hq
    (fun v => (h v).2.2.2) (fun v => (h v).2.1)
  obtain ⟨pre, hpre, hvpre⟩ := G.capped_base_walk W p₁ hp₁ rfl rfl
  obtain ⟨post, hpost, hvpost⟩ := G.capped_base_walk W q₂ hq₂ rfl rfl
  obtain ⟨toHub, hTo, -⟩ := G.capped_detour_walk W p₂ hp₂ rfl rfl
  obtain ⟨fromHub, hFrom, -⟩ := G.capped_detour_walk W q₁ hq₁ rfl rfl
  rw [hvp, ← hvpre] at hP
  rw [hvq, ← hvpost] at hQ
  exact ⟨pre, post, toHub, fromHub, (List.nodup_append.mp hP).1.of_map _,
    (List.nodup_append.mp hQ).2.1.of_map _, by rwa [hpre, hTo], by rwa [hpost, hFrom]⟩

end ATSP.Network

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

private noncomputable def arcCount {X : Type} (L : List X) (e : X) : ℕ := by
  classical
  exact L.count e

private theorem arcCount_append {X : Type} (L R : List X) (e : X) :
    arcCount (L ++ R) e = arcCount L e + arcCount R e := by
  classical
  exact List.count_append

private theorem arcCount_cons {X : Type} (L : List X) (a e : X) (h : a ≠ e) :
    arcCount (a :: L) e = arcCount L e := by
  classical
  simp [arcCount, h]

private theorem arcCount_map {X Y : Type} (f : X → Y) (hf : Function.Injective f)
    (L : List X) (e : X) : arcCount (L.map f) (f e) = arcCount L e := by
  classical
  exact List.count_map_of_injective L f hf e

private theorem arcCount_disjoint {X Y : Type} (f : X → Y) (L : List X) (e : Y)
    (h : ∀ x, f x ≠ e) : arcCount (L.map f) e = 0 := by
  classical
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨x, -, hx⟩ := List.mem_map.mp hm
  exact h x hx

/-- The matched pairs give boundary-to-boundary base walks and a
separate, capacity-bounded collection of internal detours. -/
theorem capped_crossings (maxflow : CoverMaxFlow)
    (z : (A × Bool) ⊕ (V × Bool) → ℚ) (k : A → ℚ)
    (W : Set V) (hub : V) (hhub : hub ∈ W)
    (hz : ∀ e, 0 ≤ z e) (hk : ∀ a, 0 ≤ k a)
    (hzBal : G.coverSplit.Balanced z) (hkBal : G.Balanced k)
    (hkint : ∀ a, 0 < k a → G.tail a ∈ W ∧ G.head a ∈ W)
    (hup : ∀ v ∈ W, z (.inr (v, false)) = 0)
    (hcut : ∀ S T : Set V, hub ∈ S → S ⊆ T → T ⊆ W →
      1 / 2 ≤ G.incoming k S + G.incoming (fun a => z (.inl (a, true))) T) :
    ∃ (F : G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W)) (switch : Fin F.scale → V)
      (toHub : ∀ j, G.Walk (switch j) hub) (fromHub : ∀ j, G.Walk hub (switch j)),
      (∀ e, F.removed e + F.incoming e + F.outgoing e ≤ z e) ∧
      (∀ j, (switch j, true) ∈ (F.routes j).inner.vertices ∧
        (G.coverSplit.head (F.routes j).entry).2 = true ∧
        (toHub j).vertices ⊆ W ∧ (fromHub j).vertices ⊆ W) ∧
      ∀ a, (∑ j, (((toHub j).counts a : ℚ) + ((fromHub j).counts a : ℚ))) /
        (2 * (F.scale : ℚ)) ≤ k a := by
  classical
  let K := G.cappedNetwork W
  obtain ⟨scale, alpha, switch, P, Q, hs, hswitch, hsimple, hmatch, hUse⟩ :=
    G.capped_paired_paths maxflow z k W hub hhub hz hk hzBal hkBal hkint hcut
  choose pre post toHub fromHub hPre hPost hp hq using
    fun j => G.capped_path_fragments W (switch j) hub (P j) (Q j) (hsimple j).1 (hsimple j).2 (hmatch j)
  choose route hCount hHub hEntry hExit using fun j =>
    G.coverSplit.rooted_crossing (show (switch j, true) ∈ Prod.fst ⁻¹' W from hswitch j)
      (pre j) (post j) (hPre j) (hPost j)
  let F : G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W) := ⟨scale, hs, route⟩
  have hden : (0 : ℚ) < 2 * (scale : ℚ) := by positivity
  have base (j) (e : (A × Bool) ⊕ (V × Bool)) :
      (P j).counts (.inl e) = (pre j).counts e ∧ (Q j).counts (.inl e) = (post j).counts e := by
    change arcCount (P j).arcs (.inl e) = arcCount (pre j).arcs e ∧
      arcCount (Q j).arcs (.inl e) = arcCount (post j).arcs e
    rw [hp j, hq j, arcCount_append, arcCount_append, arcCount_cons _ _ _ (by simp),
      arcCount_cons _ _ _ (by simp)]
    rw [arcCount_map _ Sum.inl_injective, arcCount_map _ Sum.inl_injective,
      arcCount_disjoint _ _ _ (fun _ => by simp), arcCount_disjoint _ _ _ (fun _ => by simp)]
    simp
  have detour (j) (a : A) :
      (P j).counts (.inr (.inl a)) = (toHub j).counts a ∧
        (Q j).counts (.inr (.inl a)) = (fromHub j).counts a := by
    change arcCount (P j).arcs (.inr (.inl a)) = arcCount (toHub j).arcs a ∧
      arcCount (Q j).arcs (.inr (.inl a)) = arcCount (fromHub j).arcs a
    rw [hp j, hq j, arcCount_append, arcCount_append, arcCount_cons _ _ _ (by simp),
      arcCount_cons _ _ _ (by simp)]
    let f (a : A) : ((A × Bool) ⊕ (V × Bool)) ⊕ A ⊕ (V × Bool) := .inr (.inl a)
    have hf : Function.Injective f := Sum.inr_injective.comp Sum.inl_injective
    rw [arcCount_map f hf, arcCount_map f hf,
      arcCount_disjoint _ _ _ (fun _ => by simp), arcCount_disjoint _ _ _ (fun _ => by simp)]
    simp
  have baseCap (e) : (∑ j, (((pre j).counts e : ℚ) + ((post j).counts e : ℚ))) ≤
      (2 * (scale : ℚ)) * z e := by
    simpa only [(base _ e).1, (base _ e).2, cappedNetworkFlow] using hUse (.inl e)
  have detourCap (a) : (∑ j, (((toHub j).counts a : ℚ) + ((fromHub j).counts a : ℚ))) ≤
      (2 * (scale : ℚ)) * k a := by
    simpa only [(detour _ a).1, (detour _ a).2, cappedNetworkFlow] using hUse (.inr (.inl a))
  have positiveUse (f : ℚ) (e : Fin scale → ℚ) (j : Fin scale) (hj : 0 < e j)
      (hn : ∀ i, 0 ≤ e i) (hb : ∑ i, e i ≤ (2 * (scale : ℚ)) * f) : 0 < f := by
    have h := hj.trans_le ((Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ j)).trans hb)
    by_contra! hno
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hden.le hno)) h
  refine ⟨F, switch, toHub, fromHub, ?_, ?_, ?_⟩
  · intro e
    dsimp only [F, CoverPathFamily.removed, CoverPathFamily.incoming, CoverPathFamily.outgoing]
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [hCount]
    rw [div_le_iff₀ hden, mul_comm (z e)]
    exact baseCap e
  · intro j
    refine ⟨hHub j, ?_, ?_, ?_⟩
    · obtain ⟨insidePre, hInside, hArc⟩ := hEntry j
      by_contra he
      have hFalse : (G.coverSplit.head (route j).entry).2 = false :=
        Bool.eq_false_iff.mpr he
      have hEnd := G.lower_walk_end hup insidePre hFalse hInside (fun e hem => ?_)
      cases hEnd
      have hmem : e ∈ (pre j).arcs := by rw [hArc]; exact List.mem_cons_of_mem _ hem
      have hc : (0 : ℚ) < ((pre j).counts e : ℚ) := by exact_mod_cast ((pre j).counts_pos e).2 hmem
      exact positiveUse (z e) _ j (by linarith [show (0 : ℚ) ≤ ((post j).counts e : ℚ) by positivity])
        (fun _ => by positivity) (baseCap e)
    · apply (toHub j).vertices_subset hhub
      intro a ha
      have hc : (0 : ℚ) < ((toHub j).counts a : ℚ) := by exact_mod_cast ((toHub j).counts_pos a).2 ha
      exact (hkint a (positiveUse (k a) _ j (by
        linarith [show (0 : ℚ) ≤ ((fromHub j).counts a : ℚ) by positivity])
        (fun _ => by positivity) (detourCap a))).1
    · apply (fromHub j).vertices_subset (hswitch j)
      intro a ha
      have hc : (0 : ℚ) < ((fromHub j).counts a : ℚ) := by exact_mod_cast ((fromHub j).counts_pos a).2 ha
      exact (hkint a (positiveUse (k a) _ j (by
        linarith [show (0 : ℚ) ≤ ((toHub j).counts a : ℚ) by positivity])
        (fun _ => by positivity) (detourCap a))).1
  · intro a
    change (∑ j, _) / (2 * (scale : ℚ)) ≤ k a
    rw [div_le_iff₀ hden, mul_comm (k a)]
    exact detourCap a

end ATSP.Network
