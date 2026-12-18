import ATSP.ConnectorFace

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type*} [Fintype V] [Fintype A] (G : Network V A)

section Minimum

variable {g p₀ p : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
variable (h : G.ConnectorFace g p₀ W capped hub μ p)
variable (hlock : ∀ i : ConnectorConstraint A W capped hub, G.connectorSlack g p μ i = 0 →
  ∀ q, G.ConnectorFace g p₀ W capped hub μ q → G.connectorSlack g q μ i = 0)

omit [Fintype V] in
include h in
private theorem tight_contains {S T : Set V}
    (hs : hub ∈ S) (hst : S ⊆ T) (ht : T ⊆ W)
    (htight : G.connectorCut p (fun a => g a - p a) S T = μ)
    (hmin : ∀ U R : Set V, hub ∈ U → U ⊆ R → U ⊆ S → R ⊆ T →
      G.connectorCut p (fun a => g a - p a) U R = μ → U = S ∧ R = T)
    (Q : ConnectorShore W hub)
    (hq : G.connectorSlack g p μ (.inr (.inr (.inr Q)) : ConnectorConstraint A W capped hub) = 0) :
    S ⊆ Q.1.1 ∧ T ⊆ Q.1.2 :=
  G.minimum_connector_pair_nested (ConnectorFace.nonneg G h)
    (fun a => sub_nonneg.mpr (ConnectorFace.le_capacity G h a))
    (ConnectorFace.cut G h) hs hst ht Q.2.1 Q.2.2.1 Q.2.2.2
    htight (sub_eq_zero.mp hq) hmin

include h hlock in
/-- Throughput caps on the inner shore of a small minimum connector
pair are slack. A saturated cap permits removing a positive cycle
inside the outer shore, which improves that cap at a locked point. -/
theorem connector_inner_caps_slack {S T : Set V}
    (hs : hub ∈ S) (hst : S ⊆ T) (ht : T ⊆ W)
    (htight : G.connectorCut p (fun a => g a - p a) S T = μ)
    (hmin : ∀ U R : Set V, hub ∈ U → U ⊆ R → U ⊆ S → R ⊆ T →
      G.connectorCut p (fun a => g a - p a) U R = μ → U = S ∧ R = T)
    (hsmall : μ < 1 / 2)
    (hflow : ∀ v ∈ W, G.outdegree p v ≤ G.indegree p v)
    {v : V} (hv : v ∈ S) (hcap : v ∈ capped) :
    G.indegree p v < 1 / 2 := by
  let k := fun a => g a - p a
  have hk : 0 ≤ G.incoming k S := by
    refine Finset.sum_nonneg fun a _ => ?_
    split
    · exact sub_nonneg.mpr (ConnectorFace.le_capacity G h a)
    · exact le_rfl
  by_contra! hge
  have hsat := le_antisymm (ConnectorFace.cap G h v hcap) hge
  have hexcess : G.incoming p T < G.indegree p v := by
    change G.incoming k S + G.incoming p T = μ at htight
    linarith
  obtain ⟨a, htail, hpos, hhead, hreach⟩ :=
    G.internal_cycle_of_excess_indegree (ConnectorFace.nonneg G h) (hst hv)
      (fun w hw => hflow w (ht hw)) hexcess
  have hreach' : G.directedReach (G.internalSupport p T) (G.head a) (G.tail a) := htail ▸ hreach
  obtain ⟨Q, hQ⟩ := Walk.exists_of_directedReach hreach'
  let P := Walk.cons a Q
  have hPT (b : A) (hb : b ∈ P.arcs) : 0 < p b ∧ G.tail b ∈ T ∧ G.head b ∈ T := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hpos, htail ▸ hst hv, hhead⟩
    · exact G.internalSupport_pos.1 (hQ b hb)
  let d := fun b => (0 : ℝ) - P.counts b
  have hb (b : A) (hn : ¬ (G.tail b ∈ W ∧ G.head b ∈ W)) : d b = 0 := by
    have hz := Nat.eq_zero_of_not_pos fun hp =>
      let hends := (hPT b ((P.counts_pos b).1 hp)).2
      hn ⟨ht hends.1, ht hends.2⟩
    simp [d, hz]
  have hd (w : V) : G.divergence d w = 0 := by
    dsimp [d]
    rw [G.divergence_sub, G.walk_divergence]
    simp [divergence, indegree, outdegree]
  have hslopes (i : ConnectorConstraint A W capped hub)
      (hi : G.connectorSlack g p μ i = 0) : 0 ≤ G.connectorSlope d i := by
    rcases i with b | b | w | R
    · have hz := Nat.eq_zero_of_not_pos fun hp =>
        (ne_of_gt (hPT b ((P.counts_pos b).1 hp)).1) hi
      simp [connectorSlope, d, hz]
    · simp [connectorSlope, d]
    · simp only [connectorSlope, d, G.indegree_sub]
      have hzero : G.indegree (fun _ : A => (0 : ℝ)) w = 0 := by simp [indegree]
      rw [hzero, zero_sub, neg_neg]
      exact G.walk_indegree_nonneg P w
    · have hsub := (tight_contains G h hs hst ht htight hmin R hi).2
      have hzero : G.incoming (fun b => (P.counts b : ℝ)) R.1.2 = 0 :=
        G.walk_incoming_zero P (fun b hb he => he.1 (hsub (hPT b hb).2.1))
      simp only [connectorSlope, d, G.incoming_sub]
      have hz (D : Set V) : G.incoming (fun _ : A => (0 : ℝ)) D = 0 := by simp [incoming]
      rw [hz, hz, hzero]
      linarith [G.walk_incoming_nonneg P R.1.1]
  let i : ConnectorConstraint A W capped hub := .inr (.inr (.inl ⟨v, hcap⟩))
  have hi : G.connectorSlack g p μ i = 0 := sub_eq_zero.mpr hsat.symm
  have hz := ConnectorFace.slope_zero G h hlock hb hd hslopes i hi
  have hpOut := G.walk_outdegree_pos P (show a ∈ P.arcs from List.mem_cons_self)
  have hbalance := G.walk_divergence P v
  have hpOut' : 0 < G.outdegree (fun b => (P.counts b : ℝ)) v :=
    Eq.mp (congrArg (fun w => 0 < G.outdegree (fun b => (P.counts b : ℝ)) w) htail) hpOut
  simp only [connectorSlope, i, d, G.indegree_sub] at hz
  have hzero : G.indegree (fun _ : A => (0 : ℝ)) v = 0 := by simp [indegree]
  rw [hzero] at hz
  unfold divergence at hbalance
  rw [sub_self] at hbalance
  linarith

include h hlock in
/-- At a small locked minimum, a positive base-flow excursion would
improve the minimum cut by swapping it with a return-layer path. -/
theorem connector_no_excursion {S T : Set V}
    (hs : hub ∈ S) (hst : S ⊆ T) (ht : T ⊆ W)
    (htight : G.connectorCut p (fun a => g a - p a) S T = μ)
    (hmin : ∀ U R : Set V, hub ∈ U → U ⊆ R → U ⊆ S → R ⊆ T →
      G.connectorCut p (fun a => g a - p a) U R = μ → U = S ∧ R = T)
    (hsmall : μ < 1 / 2)
    (hflow : ∀ v ∈ W, G.outdegree p v ≤ G.indegree p v)
    (hbal : G.Balanced (fun a => g a - p a))
    (a : A) (ha : 0 < p a) (htail : G.tail a ∈ S)
    (hhead : G.head a ∈ T) (hnot : G.head a ∉ S)
    (v : V) (hv : v ∈ S)
    (hreturn : G.directedReach (G.internalSupport p T) (G.head a) v) :
    False := by
  let k := fun a => g a - p a
  obtain ⟨P₀, hP₀⟩ := Walk.exists_of_directedReach hreturn
  let P := Walk.cons a P₀
  have hP (b : A) (hb : b ∈ P.arcs) : 0 < p b ∧ G.tail b ∈ T ∧ G.head b ∈ T := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨ha, hst htail, hhead⟩
    · exact G.internalSupport_pos.1 (hP₀ b hb)
  have hk (b : A) : 0 ≤ k b := sub_nonneg.mpr (ConnectorFace.le_capacity G h b)
  have hQreach : G.directedReach (G.internalSupport k S) (G.tail a) v := by
    apply G.minimum_connector_inner_strong hk hbal hs hst ht (ConnectorFace.cut G h) htight _ htail hv
    exact fun U hu hsub hcut => (hmin U T hu (hsub.trans hst) hsub Set.Subset.rfl hcut).1
  obtain ⟨Q, hQ₀⟩ := Walk.exists_of_directedReach hQreach
  have hQ (b : A) (hb : b ∈ Q.arcs) : 0 < k b ∧ G.tail b ∈ S ∧ G.head b ∈ S :=
    G.internalSupport_pos.1 (hQ₀ b hb)
  have hQin : Q.vertices ⊆ S := Q.vertices_subset hv (fun b hb => (hQ b hb).2.1)
  let d := fun b => (Q.counts b : ℝ) - P.counts b
  have hbound (b : A) (hn : ¬ (G.tail b ∈ W ∧ G.head b ∈ W)) : d b = 0 := by
    have hp := Nat.eq_zero_of_not_pos fun hpos =>
      let he := (hP b ((P.counts_pos b).1 hpos)).2
      hn ⟨ht he.1, ht he.2⟩
    have hq := Nat.eq_zero_of_not_pos fun hpos =>
      let he := (hQ b ((Q.counts_pos b).1 hpos)).2
      hn ⟨ht (hst he.1), ht (hst he.2)⟩
    simp [d, hp, hq]
  have hdiv (w : V) : G.divergence d w = 0 := by
    dsimp [d]
    rw [G.divergence_sub, G.walk_divergence, G.walk_divergence, sub_self]
  have hslopes (i : ConnectorConstraint A W capped hub)
      (hi : G.connectorSlack g p μ i = 0) : 0 ≤ G.connectorSlope d i := by
    rcases i with b | b | w | R
    · have hz := Nat.eq_zero_of_not_pos fun hp =>
        (ne_of_gt (hP b ((P.counts_pos b).1 hp)).1) hi
      simp [connectorSlope, d, hz]
    · have heq : k b = 0 := hi
      have hz := Nat.eq_zero_of_not_pos fun hq =>
        (ne_of_gt (hQ b ((Q.counts_pos b).1 hq)).1) heq
      simp [connectorSlope, d, hz]
    · have hw : w.1 ∉ S := by
        intro hw
        have hslack := connector_inner_caps_slack G h hlock hs hst ht htight hmin hsmall hflow hw w.2
        have hzero : 1 / 2 - G.indegree p w.1 = 0 := hi
        linarith
      have hz := G.walk_indegree_zero Q (fun hmem => hw (hQin hmem))
      simp only [connectorSlope, d, G.indegree_sub, hz, zero_sub, neg_neg]
      exact G.walk_indegree_nonneg P w
    · obtain ⟨hS, hT⟩ := tight_contains G h hs hst ht htight hmin R hi
      have hQ₁ := G.walk_incoming_zero Q
        (S := R.1.1) (fun b hb he => he.1 (hS (hQ b hb).2.1))
      have hQ₂ := G.walk_incoming_zero Q
        (S := R.1.2) (fun b hb he => he.1 (hT (hst (hQ b hb).2.1)))
      have hP₂ := G.walk_incoming_zero P
        (S := R.1.2) (fun b hb he => he.1 (hT (hP b hb).2.1))
      simp only [connectorSlope, d, G.incoming_sub, hQ₁, hQ₂, hP₂]
      linarith [G.walk_incoming_nonneg P R.1.1]
  let i : ConnectorConstraint A W capped hub := .inr (.inr (.inr ⟨(S, T), hs, hst, ht⟩))
  have hi : G.connectorSlack g p μ i = 0 := sub_eq_zero.mpr htight
  have hz := ConnectorFace.slope_zero G h hlock hbound hdiv hslopes i hi
  have hQ₁ := G.walk_incoming_zero Q (S := S) (fun b hb he => he.1 (hQ b hb).2.1)
  have hQ₂ := G.walk_incoming_zero Q (S := T) (fun b hb he => he.1 (hst (hQ b hb).2.1))
  have hP₂ := G.walk_incoming_zero P (S := T) (fun b hb he => he.1 (hP b hb).2.1)
  have hP₁ := G.walk_incoming_pos P
    (P.has_entering_arc hv ⟨G.head a, Or.inr P₀.start_mem, hnot⟩)
  simp only [i, connectorSlope, d, G.incoming_sub, hQ₁, hQ₂, hP₂] at hz
  linarith

include h hlock in
/-- The optimized capped connector has value at least one half. This
is the cut bound needed before applying max-flow/min-cut to obtain paths. -/
theorem connector_value_half {S T : Set V}
    (hs : hub ∈ S) (hst : S ⊆ T) (ht : T ⊆ W)
    (htight : G.connectorCut p (fun a => g a - p a) S T = μ)
    (hmin : ∀ U R : Set V, hub ∈ U → U ⊆ R → U ⊆ S → R ⊆ T →
      G.connectorCut p (fun a => g a - p a) U R = μ → U = S ∧ R = T)
    (hflow : ∀ v ∈ W, G.outdegree p v ≤ G.indegree p v)
    (hbal : G.Balanced (fun a => g a - p a))
    (hcut : ∀ U : Set V, U.Nonempty → U ⊆ W → 1 / 2 ≤ G.incoming g U) :
    1 / 2 ≤ μ := by
  by_contra! hsmall
  have hle := G.connector_cut_lower_bound (k := fun a => g a - p a) (ConnectorFace.nonneg G h) hst
    (fun v hv => hflow v (ht hv))
    (connector_no_excursion G h hlock hs hst ht htight hmin hsmall hflow hbal)
  have hfun : (fun a => p a + (g a - p a)) = g := by funext a; ring
  rw [hfun, htight] at hle
  exact (not_lt_of_ge ((hcut S ⟨hub, hs⟩ (hst.trans ht)).trans hle)) hsmall

end Minimum
/-- The cut guarantee for the capped-flow LP. Optimality supplies an
attained value. Choosing a locked point and an inclusion-minimal
minimum pair, and proving that its value is at least a half, are internal
to this theorem. -/
theorem optimized_connector_half {g p₀ p : A → ℝ} {W capped : Set V} {hub : V} {μ : ℝ}
    (hhub : hub ∈ W)
    (h : G.ConnectorFace g p₀ W capped hub μ p)
    (hmax : ∀ ν q, G.ConnectorFace g p₀ W capped hub ν q → ν ≤ μ)
    (hflow₀ : ∀ v ∈ W, G.outdegree p₀ v ≤ G.indegree p₀ v)
    (hdiv : ∀ v, G.divergence g v = G.divergence p₀ v)
    (hcut : ∀ U : Set V, U.Nonempty → U ⊆ W → 1 / 2 ≤ G.incoming g U) :
    1 / 2 ≤ μ := by
  classical
  obtain ⟨q, hq, hlock⟩ := ConnectorFace.exists_locked G h
  let k := fun a => g a - q a
  letI : Fintype (ConnectorShore W hub) := Fintype.ofFinite _
  let value (s : ConnectorShore W hub) := G.connectorCut q k s.1.1 s.1.2
  have hne : (Finset.univ : Finset (ConnectorShore W hub)).Nonempty :=
    ⟨⟨(W, W), hhub, Set.Subset.rfl, Set.Subset.rfl⟩, Finset.mem_univ _⟩
  obtain ⟨smallest, -, hsmallest⟩ := Finset.exists_min_image Finset.univ value hne
  have hEq : value smallest = μ := by
    apply le_antisymm
    · apply hmax _ q
      refine ⟨hq.same_boundary, hq.same_divergence, ?_⟩
      intro i
      rcases i with a | a | v | s
      · exact hq.slack (.inl a)
      · exact hq.slack (.inr (.inl a))
      · exact hq.slack (.inr (.inr (.inl v)))
      · exact sub_nonneg.mpr (hsmallest s (Finset.mem_univ _))
    · exact ConnectorFace.cut G hq _ _ smallest.2.1 smallest.2.2.1 smallest.2.2.2
  let tight := Finset.univ.filter fun s : ConnectorShore W hub => value s = μ
  let size (s : Set V) := (Finset.univ.filter fun v => v ∈ s).card
  let pairSize (s : ConnectorShore W hub) := size s.1.1 + size s.1.2
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image tight pairSize
    (show tight.Nonempty from ⟨smallest, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩)
  have hstight := (Finset.mem_filter.mp hs).2
  have hminimal (U R : Set V) (hu : hub ∈ U) (hur : U ⊆ R)
      (huS : U ⊆ s.1.1) (hrT : R ⊆ s.1.2)
      (heq : G.connectorCut q k U R = μ) : U = s.1.1 ∧ R = s.1.2 := by
    let t : ConnectorShore W hub := ⟨(U, R), hu, hur, hrT.trans s.2.2.2⟩
    have hsum : size s.1.1 + size s.1.2 ≤ size U + size R :=
      hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    have sub_fin {X Y : Set V} (hXY : X ⊆ Y) :
        (Finset.univ.filter fun v => v ∈ X) ⊆ (Finset.univ.filter fun v => v ∈ Y) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hXY (Finset.mem_filter.mp hv).2⟩
    have huCard := Finset.card_le_card (sub_fin huS)
    have hrCard := Finset.card_le_card (sub_fin hrT)
    have eq_of_size {X Y : Set V} (hXY : X ⊆ Y) (hc : size Y ≤ size X) : X = Y := by
      have hfin := Finset.eq_of_subset_of_card_le (sub_fin hXY) hc
      ext v
      simpa using Finset.ext_iff.mp hfin v
    dsimp [size] at hsum
    exact ⟨eq_of_size huS (by dsimp [size]; omega), eq_of_size hrT (by dsimp [size]; omega)⟩
  have hflow (v : V) (hv : v ∈ W) : G.outdegree q v ≤ G.indegree q v := by
    have hh := hq.same_divergence v
    unfold divergence at hh
    linarith [hflow₀ v hv]
  have hb : G.Balanced k := by
    intro v
    have hz : G.divergence k v = 0 := by
      dsimp [k]
      rw [G.divergence_sub, hq.same_divergence, hdiv, sub_self]
    exact (sub_eq_zero.mp hz).symm
  exact connector_value_half G hq hlock s.2.1 s.2.2.1 s.2.2.2 hstight hminimal hflow hb hcut

end ATSP.Network
