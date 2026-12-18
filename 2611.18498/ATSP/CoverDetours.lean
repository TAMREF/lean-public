import ATSP.CoverRoot

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- The capped connector includes the actual split network inside the
part, rooted outside, and a separate copy for the detour circulation. -/
noncomputable def cappedNetwork (W : Set V) :
    Network (Option (V × Bool) ⊕ V) (((A × Bool) ⊕ (V × Bool)) ⊕ A ⊕ (V × Bool)) where
  tail
    | .inl e => .inl ((G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)).tail e)
    | .inr (.inl a) => .inr (G.tail a)
    | .inr (.inr (v, true)) => .inl (some (v, true))
    | .inr (.inr (v, false)) => .inr v
  head
    | .inl e => .inl ((G.coverSplit.rootedRegion (Prod.fst ⁻¹' W)).head e)
    | .inr (.inl a) => .inr (G.head a)
    | .inr (.inr (v, true)) => .inr v
    | .inr (.inr (v, false)) => .inl (some (v, true))

def cappedNetworkFlow (z : (A × Bool) ⊕ (V × Bool) → ℚ)
    (k : A → ℚ) (enter leave : V → ℚ) : ((A × Bool) ⊕ (V × Bool)) ⊕ A ⊕ (V × Bool) → ℚ
  | .inl e => z e
  | .inr (.inl a) => k a
  | .inr (.inr (v, true)) => enter v
  | .inr (.inr (v, false)) => leave v

omit [Fintype V] [Fintype A] in
private theorem capped_flow_nonnegative
    {z : (A × Bool) ⊕ (V × Bool) → ℚ} {k : A → ℚ} {f h : V → ℚ}
    (hz : ∀ e, 0 ≤ z e) (hk : ∀ a, 0 ≤ k a) (hf : ∀ v, 0 ≤ f v) (hh : ∀ v, 0 ≤ h v) :
    ∀ e, 0 ≤ cappedNetworkFlow z k f h e := by
  rintro (e | a | ⟨v, b⟩)
  · exact hz e
  · exact hk a
  · cases b
    · exact hh v
    · exact hf v

private theorem capped_network_balanced (W : Set V)
    {z : (A × Bool) ⊕ (V × Bool) → ℚ} {k : A → ℚ} (a : V → ℚ)
    (hz : G.coverSplit.Balanced z) (hk : G.Balanced k) :
    (G.cappedNetwork W).Balanced (cappedNetworkFlow z k a a) := by
  classical
  intro v
  have hb (u) := (G.coverSplit.rootedRegion_balanced hz (Prod.fst ⁻¹' W)) u
  rcases v with u | u
  · have h := hb u
    unfold indegree outdegree at h ⊢
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [cappedNetwork, cappedNetworkFlow, Finset.sum_add_distrib]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.sum_add_distrib] at h
    convert h using 1 <;> congr!
  · have h := hk u
    unfold indegree outdegree at h ⊢
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [cappedNetwork, cappedNetworkFlow, h]

private theorem capped_forward_cut
    (z : (A × Bool) ⊕ (V × Bool) → ℚ) (k : A → ℚ)
    (W : Set V) (hub : V) (hhub : hub ∈ W)
    (hz : ∀ e, 0 ≤ z e) (hk : ∀ a, 0 ≤ k a)
    (hkint : ∀ a, 0 < k a → G.tail a ∈ W ∧ G.head a ∈ W)
    (hcut : ∀ S T : Set V, hub ∈ S → S ⊆ T → T ⊆ W →
      1 / 2 ≤ G.incoming k S + G.incoming (fun a => z (.inl (a, true))) T)
    (S : Set (Option (V × Bool) ⊕ V))
    (hs : Sum.inl none ∉ S) (ht : Sum.inr hub ∈ S) :
    1 / 2 ≤ (G.cappedNetwork W).incoming
      (cappedNetworkFlow z k (fun v => if v ∈ W then 1 / 2 else 0) (fun _ => 0)) S := by
  let K := G.cappedNetwork W
  let X := cappedNetworkFlow z k (fun v => if v ∈ W then 1 / 2 else 0) (fun _ => 0)
  have hX : ∀ e, 0 ≤ X e := capped_flow_nonnegative hz hk
    (f := fun v => if v ∈ W then 1 / 2 else 0) (h := fun _ => 0)
    (fun v => by split <;> norm_num) (fun _ => le_rfl)
  by_cases hbad : ∃ v ∈ W, Sum.inr v ∈ S ∧ Sum.inl (some (v, true)) ∉ S
  · obtain ⟨v, hv, hV, hU⟩ := hbad
    have he : K.enters S (.inr (.inr (v, true))) := ⟨hU, hV⟩
    change 1 / 2 ≤ K.incoming X S
    unfold incoming
    have hsingle := Finset.single_le_sum (s := Finset.univ)
      (f := fun e => if K.enters S e then X e else 0)
      (fun e _ => by split <;> first | exact hX e | exact le_rfl)
      (Finset.mem_univ (.inr (.inr (v, true))))
    simpa [X, he, cappedNetworkFlow, hv] using hsingle
  · let inner := {v ∈ W | Sum.inr v ∈ S}
    let outer := {v ∈ W | Sum.inl (some (v, true)) ∈ S}
    have hle := hcut inner outer ⟨hhub, ht⟩ (fun v hv =>
      ⟨hv.1, by_contra fun h => hbad ⟨v, hv.1, hv.2, h⟩⟩) (fun _ h => h.1)
    apply hle.trans
    change _ ≤ K.incoming X S
    unfold incoming
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hin (a : A) (ha : G.enters outer a) : K.enters S (.inl (.inl (a, true))) := by
      constructor
      · change Sum.inl (regionRoot (Prod.fst ⁻¹' W) (G.tail a, true)) ∉ S
        by_cases h : G.tail a ∈ W
        · simp only [regionRoot, Set.mem_preimage, h, if_true]
          exact fun ht => ha.1 ⟨h, ht⟩
        · simpa [regionRoot, h] using hs
      · change Sum.inl (regionRoot (Prod.fst ⁻¹' W) (G.head a, true)) ∈ S
        simp only [regionRoot, Set.mem_preimage, ha.2.1, if_true]
        exact ha.2.2
    have hupper : (∑ a, if G.enters outer a then z (.inl (a, true)) else 0) ≤
        ∑ e, if K.enters S (.inl e) then X (.inl e) else 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hzero : 0 ≤ ∑ e : V × Bool, if K.enters S (.inl (.inr e))
          then X (.inl (.inr e)) else 0 := by
        refine Finset.sum_nonneg fun e _ => ?_
        split <;> first | exact hX _ | exact le_rfl
      have hlow : 0 ≤ ∑ a, if K.enters S (.inl (.inl (a, false)))
          then X (.inl (.inl (a, false))) else 0 := by
        refine Finset.sum_nonneg fun a _ => ?_
        split <;> first | exact hX _ | exact le_rfl
      have h := Finset.sum_le_sum (s := Finset.univ) (f := fun a => if G.enters outer a
          then z (.inl (a, true)) else 0)
          (g := fun a => if K.enters S (.inl (.inl (a, true)))
            then X (.inl (.inl (a, true))) else 0) fun a _ => by
        by_cases ha : G.enters outer a
        · simp [ha, hin a ha, X, cappedNetworkFlow]
        · simp only [if_neg ha]
          split <;> first | exact hX _ | exact le_rfl
      simp only [Fintype.sum_bool, Finset.sum_add_distrib]
      linarith
    have hdetour : (∑ a, if G.enters inner a then k a else 0) ≤
        ∑ a, if K.enters S (.inr (.inl a)) then X (.inr (.inl a)) else 0 := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : G.enters inner a
      · by_cases hp : 0 < k a
        · have hp' := hkint a hp
          have he : K.enters S (.inr (.inl a)) := ⟨fun ht => ha.1 ⟨hp'.1, ht⟩, ha.2.2⟩
          simp [ha, he, X, cappedNetworkFlow]
        · have hzero := le_antisymm (le_of_not_gt hp) (hk a)
          simp [X, cappedNetworkFlow, hzero]
      · simp only [if_neg ha]
        split <;> first | exact hX _ | exact le_rfl
    have hswitch : 0 ≤ ∑ e : V × Bool, if K.enters S (.inr (.inr e))
        then X (.inr (.inr e)) else 0 := by
      refine Finset.sum_nonneg fun e _ => ?_
      split <;> first | exact hX _ | exact le_rfl
    simp only [Fintype.sum_sum_type] at hupper ⊢
    linarith

private theorem detour_cut_enter (W : Set V)
    (f : ((A × Bool) ⊕ (V × Bool)) ⊕ A ⊕ (V × Bool) → ℚ) :
    (G.cappedNetwork W).incoming f (Set.range (Sum.inr : V → Option (V × Bool) ⊕ V)) =
      ∑ v, f (.inr (.inr (v, true))) := by
  unfold incoming
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, cappedNetwork, enters]

private theorem detour_cut_leave (W : Set V)
    (f : ((A × Bool) ⊕ (V × Bool)) ⊕ A ⊕ (V × Bool) → ℚ) :
    (G.cappedNetwork W).incoming f (Set.range (Sum.inr : V → Option (V × Bool) ⊕ V))ᶜ =
      ∑ v, f (.inr (.inr (v, false))) := by
  unfold incoming
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, cappedNetwork, enters]

/-- If a connector walk cannot switch back, it enters the detour layer
exactly once. The same statement with layers exchanged applies to
the return walks. -/
theorem capped_path_one_switch (W : Set V) (w : V)
    (P : (G.cappedNetwork W).Walk (.inl none) (.inr w))
    (hP : ∀ v, P.counts (.inr (.inr (v, false))) = 0)
    (Q : (G.cappedNetwork W).Walk (.inr w) (.inl none))
    (hQ : ∀ v, Q.counts (.inr (.inr (v, true))) = 0) :
    (∑ v, P.counts (.inr (.inr (v, true)))) = 1 ∧
      (∑ v, Q.counts (.inr (.inr (v, false)))) = 1 := by
  let S := Set.range (Sum.inr : V → Option (V × Bool) ⊕ V)
  have hp := (G.cappedNetwork W).flow_cut_value P.rational_flowValue
    (S := S) (by simp [S]) (by simp [S])
  have hq := (G.cappedNetwork W).flow_cut_value Q.rational_flowValue
    (S := Sᶜ) (by simp [S]) (by simp [S])
  rw [G.detour_cut_enter, G.detour_cut_leave] at hp
  rw [compl_compl, G.detour_cut_enter, G.detour_cut_leave] at hq
  simp only [hP, Nat.cast_zero, Finset.sum_const_zero, sub_zero] at hp
  simp only [hQ, Nat.cast_zero, Finset.sum_const_zero, sub_zero] at hq
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hq⟩


/-- Construct the connector and its return family. The reverse switch
at each port has the same capacity as the forward flow through that
port. This makes the forward and backward paths available for matching
by the vertex at which they switch. -/
theorem capped_half_paths (maxflow : CoverMaxFlow)
    (z : (A × Bool) ⊕ (V × Bool) → ℚ) (k : A → ℚ)
    (W : Set V) (hub : V) (hhub : hub ∈ W)
    (hz : ∀ e, 0 ≤ z e) (hk : ∀ a, 0 ≤ k a)
    (hzBal : G.coverSplit.Balanced z) (hkBal : G.Balanced k)
    (hkint : ∀ a, 0 < k a → G.tail a ∈ W ∧ G.head a ∈ W)
    (hcut : ∀ S T : Set V, hub ∈ S → S ⊆ T → T ⊆ W →
      1 / 2 ≤ G.incoming k S + G.incoming (fun a => z (.inl (a, true))) T) :
    let K := G.cappedNetwork W
    ∃ (scale : ℕ) (alpha : V → ℚ)
      (forward : List (K.Walk (.inl none) (.inr hub)))
      (backward : List (K.Walk (.inr hub) (.inl none))),
      0 < scale ∧ forward.length = scale ∧ backward.length = scale ∧
      (∀ v ∉ W, alpha v = 0) ∧
      (∀ P ∈ forward, P.vertexList.Nodup) ∧ (∀ Q ∈ backward, Q.vertexList.Nodup) ∧
      (∀ v, K.pathUsage forward (.inr (.inr (v, false))) = 0 ∧
        K.pathUsage backward (.inr (.inr (v, true))) = 0 ∧
        (K.pathUsage forward (.inr (.inr (v, true))) : ℚ) ≤ 2 * (scale : ℚ) * alpha v ∧
        (K.pathUsage backward (.inr (.inr (v, false))) : ℚ) ≤ 2 * (scale : ℚ) * alpha v) ∧
      (∀ P ∈ forward, (∑ v, P.counts (.inr (.inr (v, true)))) = 1) ∧
      (∀ Q ∈ backward, (∑ v, Q.counts (.inr (.inr (v, false)))) = 1) ∧
      (∀ v, K.pathUsage forward (.inr (.inr (v, true))) =
        K.pathUsage backward (.inr (.inr (v, false)))) ∧
      ∀ e, (K.pathUsage forward e : ℚ) + (K.pathUsage backward e : ℚ) ≤
        (2 * (scale : ℚ)) * cappedNetworkFlow z k alpha alpha e := by
  let K := G.cappedNetwork W
  let X := cappedNetworkFlow z k (fun v => if v ∈ W then 1 / 2 else 0) (fun _ => 0)
  obtain ⟨f, hf, hF⟩ := maxflow K X (.inl none) (.inr hub) (1 / 2) (by simp) (by norm_num)
    (capped_flow_nonnegative hz hk (fun v => by split <;> norm_num) (fun _ => le_rfl))
    (G.capped_forward_cut z k W hub hhub hz hk hkint hcut)
  let alpha (v : V) := f (.inr (.inr (v, true)))
  let C := cappedNetworkFlow z k alpha alpha
  have hfC (e) : f e ≤ C e := by
    rcases e with e | a | ⟨v, b⟩
    · exact (hf (.inl e)).2
    · exact (hf (.inr (.inl a))).2
    · cases b
      · exact ((hf (.inr (.inr (v, false)))).2).trans (hf (.inr (.inr (v, true)))).1
      · exact le_rfl
  let rem (e) := C e - f e
  have hr (e) : 0 ≤ rem e := sub_nonneg.mpr (hfC e)
  have hR := K.reversed_residual (G.capped_network_balanced W alpha hzBal hkBal) hF
  obtain ⟨g, hg, hG⟩ := maxflow K rem (.inr hub) (.inl none) (1 / 2) (by simp) (by norm_num)
    hr (fun _ hs ht => K.flow_cut_ge hR hr hs ht)
  obtain ⟨scale, P, Q, hn, hp, hq, hpSimple, hqSimple, hpLe, hqLe⟩ :=
    K.half_flow_lists f g (fun a => (hf a).1) (fun a => (hg a).1) hF hG
  have hs (v : V) :
      K.pathUsage P (.inr (.inr (v, false))) = 0 ∧
      K.pathUsage Q (.inr (.inr (v, true))) = 0 ∧
      (K.pathUsage P (.inr (.inr (v, true))) : ℚ) ≤ 2 * (scale : ℚ) * alpha v ∧
      (K.pathUsage Q (.inr (.inr (v, false))) : ℚ) ≤ 2 * (scale : ℚ) * alpha v := by
    let e₀ : ((A × Bool) ⊕ (V × Bool)) ⊕ A ⊕ (V × Bool) := .inr (.inr (v, false))
    let e₁ : ((A × Bool) ⊕ (V × Bool)) ⊕ A ⊕ (V × Bool) := .inr (.inr (v, true))
    have hf₀ : f e₀ = 0 := le_antisymm (hf e₀).2 (hf e₀).1
    have hg₁ : g e₁ = 0 := le_antisymm (by simpa [rem, C, e₁, cappedNetworkFlow, alpha] using (hg e₁).2)
      (hg e₁).1
    have hp₀ := hpLe e₀
    have hq₁ := hqLe e₁
    rw [hf₀, mul_zero] at hp₀
    rw [hg₁, mul_zero] at hq₁
    refine ⟨Nat.eq_zero_of_le_zero (by exact_mod_cast hp₀),
      Nat.eq_zero_of_le_zero (by exact_mod_cast hq₁), hpLe e₁, ?_⟩
    apply (hqLe e₀).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [rem, C, e₀, cappedNetworkFlow, hf₀] using (hg e₀).2
  have hα : ∑ v, alpha v = 1 / 2 := by
    let S := Set.range (Sum.inr : V → Option (V × Bool) ⊕ V)
    have h := K.flow_cut_value hF (S := S) (by simp [S]) (by simp [S])
    change (G.cappedNetwork W).incoming f S - (G.cappedNetwork W).incoming f Sᶜ = _ at h
    rw [G.detour_cut_enter, G.detour_cut_leave] at h
    have hz (v : V) : f (.inr (.inr (v, false))) = 0 :=
      le_antisymm (hf (.inr (.inr (v, false)))).2 (hf (.inr (.inr (v, false)))).1
    simpa only [hz, Finset.sum_const_zero, sub_zero] using h
  have useZero {s t} (L : List (K.Walk s t)) (e) (hL : K.pathUsage L e = 0)
      (R : K.Walk s t) (hr : R ∈ L) : R.counts e = 0 := by
    have hh : R.counts e ∈ L.map (fun R => R.counts e) := List.mem_map_of_mem hr
    exact Nat.eq_zero_of_le_zero (hL ▸ List.le_sum_of_mem hh)
  have oneP (R : K.Walk (.inl none) (.inr hub)) (hr : R ∈ P) :
      (∑ v, R.counts (.inr (.inr (v, true)))) = 1 := by
    have hnQ : Q ≠ [] := by intro h; simp [h] at hq; omega
    obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil Q hnQ
    exact (G.capped_path_one_switch W hub R (fun v => useZero P _ (hs v).1 R hr)
      D (fun v => useZero Q _ (hs v).2.1 D hD)).1
  have oneQ (D : K.Walk (.inr hub) (.inl none)) (hD : D ∈ Q) :
      (∑ v, D.counts (.inr (.inr (v, false)))) = 1 := by
    have hnP : P ≠ [] := by intro h; simp [h] at hp; omega
    obtain ⟨R, hr⟩ := List.exists_mem_of_ne_nil P hnP
    exact (G.capped_path_one_switch W hub R (fun v => useZero P _ (hs v).1 R hr)
      D (fun v => useZero Q _ (hs v).2.1 D hD)).2
  have sumUsage {s t} (L : List (K.Walk s t)) (b : Bool)
      (h : ∀ R ∈ L, (∑ v, R.counts (.inr (.inr (v, b)))) = 1) :
      ∑ v, K.pathUsage L (.inr (.inr (v, b))) = L.length := by
    induction L with
    | nil => simp [pathUsage]
    | cons R L ih =>
      simp only [pathUsage, List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      change (∑ v, R.counts (.inr (.inr (v, b)))) +
        (∑ v, K.pathUsage L (.inr (.inr (v, b)))) = L.length + 1
      rw [h R List.mem_cons_self, ih (fun D hD => h D (List.mem_cons_of_mem _ hD)), Nat.add_comm]
  have hcap : ∑ v, 2 * (scale : ℚ) * alpha v = (scale : ℚ) := by
    rw [← Finset.mul_sum, hα]
    ring
  have hmatch (v : V) : K.pathUsage P (.inr (.inr (v, true))) =
      K.pathUsage Q (.inr (.inr (v, false))) := by
    have equal {s t} (L : List (K.Walk s t)) (b : Bool)
        (h : ∀ R ∈ L, (∑ v, R.counts (.inr (.inr (v, b)))) = 1) (hlen : L.length = scale)
        (hle : ∀ u, (K.pathUsage L (.inr (.inr (u, b))) : ℚ) ≤ 2 * (scale : ℚ) * alpha u) :
        (K.pathUsage L (.inr (.inr (v, b))) : ℚ) = 2 * (scale : ℚ) * alpha v := by
      apply le_antisymm (hle v)
      by_contra! hlt
      have hsum := Finset.sum_lt_sum (fun u _ => hle u) ⟨v, Finset.mem_univ _, hlt⟩
      rw [← Nat.cast_sum, sumUsage L b h, hlen, hcap] at hsum
      exact (lt_irrefl _ hsum)
    exact_mod_cast (equal P true oneP hp (fun u => (hs u).2.2.1)).trans
      (equal Q false oneQ hq (fun u => (hs u).2.2.2)).symm
  have hαOut (v : V) (hv : v ∉ W) : alpha v = 0 := by
    have h := hf (.inr (.inr (v, true)))
    exact le_antisymm (by simpa [X, alpha, cappedNetworkFlow, hv] using h.2) h.1
  refine ⟨scale, alpha, P, Q, hn, hp, hq, hαOut, hpSimple, hqSimple, hs, oneP, oneQ, hmatch, ?_⟩
  intro e
  have hfg : f e + g e ≤ C e := by have h := (hg e).2; dsimp [rem] at h; linarith
  calc
    _ ≤ (2 * (scale : ℚ)) * f e + (2 * (scale : ℚ)) * g e := add_le_add (hpLe e) (hqLe e)
    _ = (2 * (scale : ℚ)) * (f e + g e) := (mul_add ..).symm
    _ ≤ (2 * (scale : ℚ)) * C e := mul_le_mul_of_nonneg_left hfg (by positivity)

end ATSP.Network
