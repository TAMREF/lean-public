import ATSP.ChildSeeds
import ATSP.Passages

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} (G : Network V A)

noncomputable section

/-- The supported graph and the tight positively weighted laminar family. -/
structure StronglyLaminar [Fintype A] where
  family : Finset (Finset V)
  laminar : ATSP.Laminar family
  proper : ∀ W ∈ family, (↑W : Set V) ≠ Set.univ
  weight : Finset V → ℝ
  positive : ∀ W ∈ family, 0 < weight W
  x : A → ℚ
  support : ∀ a, 0 < x a
  feasible : G.SubtourFeasible (fun a => (x a : ℝ))
  tight : ∀ W ∈ family, G.incoming x (↑W : Set V) = 1
  connected : ∀ u v : V, Nonempty (G.Walk u v)
  internalConnected : ∀ W ∈ family, ∀ u v, u ∈ W → v ∈ W →
    ∃ P : G.Walk u v, P.vertices ⊆ (↑W : Set V)

def Walk.crossings {u v : V} (P : G.Walk u v) (S : Set V) : ℕ :=
  (P.arcs.map (fun a => if G.enters S a then 1 else 0)).sum

/-- Imported canonical paths, with the inclusion-minimal region condition
expressed by containment in each region that contains the two ports. -/
structure LaminarPaths [Fintype V] (family : Finset (Finset V)) where
  path : ∀ W : {W : Finset V // W ∈ family ∨ W = Finset.univ},
    ∀ u v : ↥(W.1 : Set V), G.Walk u.1 v.1
  inside : ∀ W u v, (path W u v).vertices ⊆ (↑W.1 : Set V)
  minimal : ∀ W u v, ∀ J ∈ family, u.1 ∈ J → v.1 ∈ J →
    (path W u v).vertices ⊆ (↑J : Set V)
  entersOnce : ∀ W u v, ∀ J ∈ family,
    (path W u v).crossings G (↑J : Set V) ≤ 1
  leavesOnce : ∀ W u v, ∀ J ∈ family,
    (path W u v).crossings G (↑J : Set V)ᶜ ≤ 1

private theorem Walk.crossing_balance {u v : V} (P : G.Walk u v) (S : Set V) :
    P.crossings G S + (if u ∈ S then 1 else 0) =
      P.crossings G Sᶜ + (if v ∈ S then 1 else 0) := by
  induction P with
  | nil => simp [Walk.crossings, Walk.arcs]
  | cons a P ih =>
    have he (T : Set V) : (Walk.cons a P).crossings G T =
        (if G.enters T a then 1 else 0) + P.crossings G T := rfl
    rw [he, he]
    by_cases ht : G.tail a ∈ S <;> by_cases hh : G.head a ∈ S <;>
      simp [enters, ht, hh] at ih ⊢ <;> omega

private theorem Walk.crossings_positive {u v : V} (P : G.Walk u v) (S : Set V) :
    0 < P.crossings G S ↔ ∃ a ∈ P.arcs, G.enters S a := by
  induction P with
  | nil => simp [Walk.crossings, Walk.arcs]
  | cons a P ih =>
    have he : (Walk.cons a P).crossings G S =
        (if G.enters S a then 1 else 0) + P.crossings G S := rfl
    rw [he]
    by_cases h : G.enters S a
    · simp [h, Walk.arcs]
    · simp [h, Walk.arcs, ih]

private theorem Walk.enters_of_visits {u v : V} (P : G.Walk u v) (S : Set V)
    (hu : u ∉ S) (hv : (S ∩ P.vertices).Nonempty) :
    ∃ a ∈ P.arcs, G.enters S a := by
  induction P with
  | nil =>
    obtain ⟨w, hw, he⟩ := hv
    have heq : w = _ := he
    exact (hu (heq ▸ hw)).elim
  | cons a P ih =>
    by_cases hh : G.head a ∈ S
    · exact ⟨a, List.mem_cons_self, hu, hh⟩
    obtain ⟨w, hw, he⟩ := hv
    rcases he with rfl | he
    · exact (hu hw).elim
    · obtain ⟨b, hb, hs⟩ := ih hh ⟨w, hw, he⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hs⟩

/-- Crossings and endpoint terms together pay twice for each set met by
a canonical path. The statement also handles a zero-edge path. -/
theorem canonical_cut_charge {u v : V} (P : G.Walk u v) (S : Set V)
    (hinside : u ∈ S → v ∈ S → P.vertices ⊆ S)
    (hin : P.crossings G S ≤ 1) (hout : P.crossings G Sᶜ ≤ 1) :
    P.crossings G S + P.crossings G Sᶜ +
      (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) =
        if (S ∩ P.vertices).Nonempty then 2 else 0 := by
  have h := P.crossing_balance G S
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have hhit : (S ∩ P.vertices).Nonempty := ⟨u, hu, P.start_mem⟩
    have hz : P.crossings G S = 0 := Nat.eq_zero_of_not_pos fun hp => by
      obtain ⟨a, ha, ht, -⟩ := (P.crossings_positive G S).1 hp
      exact ht (hinside hu hv (P.endpoints_mem ha).1)
    simp only [if_pos hu, if_pos hv, if_pos hhit] at h ⊢
    omega
  · have hhit : (S ∩ P.vertices).Nonempty := ⟨u, hu, P.start_mem⟩
    simp only [if_pos hu, if_neg hv, if_pos hhit] at h ⊢
    omega
  · have hhit : (S ∩ P.vertices).Nonempty := ⟨v, hv, P.end_mem⟩
    simp only [if_neg hu, if_pos hv, if_pos hhit] at h ⊢
    omega
  · by_cases hhit : (S ∩ P.vertices).Nonempty
    · have hpos := (P.crossings_positive G S).2 (P.enters_of_visits G S hu hhit)
      simp only [if_neg hu, if_neg hv, if_pos hhit] at h ⊢
      omega
    · have hz : P.crossings G S = 0 := Nat.eq_zero_of_not_pos fun hp => by
        obtain ⟨a, ha, -, he⟩ := (P.crossings_positive G S).1 hp
        exact hhit ⟨G.head a, he, (P.endpoints_mem ha).2⟩
      simp only [if_neg hu, if_neg hv, if_neg hhit] at h ⊢
      omega

variable [Fintype A]

def StronglyLaminar.arcCost (D : G.StronglyLaminar) (a : A) : ℝ :=
  ∑ J ∈ D.family, if G.enters (↑J : Set V) a ∨ G.enters (↑J : Set V)ᶜ a then D.weight J else 0

def StronglyLaminar.regions [Fintype V] (D : G.StronglyLaminar) : Finset (Finset V) :=
  insert Finset.univ D.family

def StronglyLaminar.endpointWeight (D : G.StronglyLaminar) (W : Finset V) (v : V) : ℝ :=
  ∑ J ∈ ATSP.descendants D.family W, if v ∈ J then D.weight J else 0

omit [Fintype A] in
private theorem Walk.cut_cost {u v : V} (P : G.Walk u v) (S : Set V) (w : ℝ) :
    (P.arcs.map (fun a => if G.enters S a ∨ G.enters Sᶜ a then w else 0)).sum =
      ((P.crossings G S : ℝ) + (P.crossings G Sᶜ : ℝ)) * w := by
  induction P with
  | nil => simp [Walk.arcs, Walk.crossings]
  | cons a P ih =>
    have he (T : Set V) : (Walk.cons a P).crossings G T =
        (if G.enters T a then 1 else 0) + P.crossings G T := rfl
    simp only [Walk.arcs, List.map_cons, List.sum_cons, ih, he, Nat.cast_add]
    by_cases h₁ : G.enters S a <;> by_cases h₂ : G.enters Sᶜ a <;> simp [h₁, h₂]
    · exact (h₁.1 (by simpa using h₂.1)).elim
    · ring
    · ring

theorem StronglyLaminar.internal_arc_cost [Fintype V] (D : G.StronglyLaminar)
    {W : Finset V} (hW : W ∈ D.family ∨ W = Finset.univ)
    (a : A) (ht : G.tail a ∈ W) (hh : G.head a ∈ W) :
    D.arcCost G a = ∑ J ∈ ATSP.descendants D.family W,
      if G.enters (↑J : Set V) a ∨ G.enters (↑J : Set V)ᶜ a then D.weight J else 0 := by
  unfold StronglyLaminar.arcCost ATSP.descendants
  symm
  apply Finset.sum_filter_of_ne
  intro J hJ hnon
  by_contra hn
  have hzero : ¬ (G.enters (↑J : Set V) a ∨ G.enters (↑J : Set V)ᶜ a) := by
    rcases hW with hW | rfl
    · rcases D.laminar.2 W hW J hJ with hdis | hsub | hsub
      · have hnt : G.tail a ∉ J := fun h => Finset.disjoint_left.mp hdis ht h
        have hnh : G.head a ∉ J := fun h => Finset.disjoint_left.mp hdis hh h
        simp [enters, hnt, hnh]
      · have ht' := hsub ht
        have hh' := hsub hh
        simp [enters, ht', hh']
      · have heq : J = W := by
          by_contra h
          exact hn (lt_of_le_of_ne hsub h)
        subst J
        simp [enters, ht, hh]
    · have hJ' : J ≠ Finset.univ := fun h => D.proper J hJ (by simp [h])
      exact (hn (lt_of_le_of_ne (Finset.subset_univ _) hJ')).elim
  simp [hzero] at hnon

omit [Fintype A] in
private theorem sum_arc_family (s : Finset (Finset V)) (f : Finset V → A → ℝ) (l : List A) :
    (l.map (fun a => ∑ J ∈ s, f J a)).sum = ∑ J ∈ s, (l.map (f J)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

/-- The augmented cost of a canonical path equals the total weight of
proper descendants it meets. This is the coverage identity used for
both local passages and fresh seeds. -/
theorem LaminarPaths.coverage_identity [Fintype V] (D : G.StronglyLaminar)
    (P : G.LaminarPaths D.family)
    (W : {W : Finset V // W ∈ D.family ∨ W = Finset.univ}) (u v : ↥(W.1 : Set V)) :
    D.endpointWeight G W.1 u.1 + multisetCost (D.arcCost G) (P.path W u v).counts +
      D.endpointWeight G W.1 v.1 =
      ∑ J ∈ ATSP.descendants D.family W.1,
        if ((↑J : Set V) ∩ (P.path W u v).vertices).Nonempty then 2 * D.weight J else 0 := by
  let Q := P.path W u v
  let ds := ATSP.descendants D.family W.1
  let f (J : Finset V) (a : A) :=
    if G.enters (↑J : Set V) a ∨ G.enters (↑J : Set V)ᶜ a then D.weight J else 0
  have heq : Q.arcs.map (D.arcCost G) = Q.arcs.map (fun a => ∑ J ∈ ds, f J a) := by
    apply List.map_congr_left
    intro a ha
    exact D.internal_arc_cost G W.2 a (P.inside W u v (Q.endpoints_mem ha).1)
      (P.inside W u v (Q.endpoints_mem ha).2)
  rw [Q.multisetCost_eq_arc_sum, heq, sum_arc_family ds f Q.arcs]
  simp only [StronglyLaminar.endpointWeight, ds, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J hJ
  have hf : J ∈ D.family := (Finset.mem_filter.mp hJ).1
  change (if u.1 ∈ J then D.weight J else 0) + (Q.arcs.map (f J)).sum +
    (if v.1 ∈ J then D.weight J else 0) = _
  have hc := G.canonical_cut_charge Q (↑J : Set V)
    (P.minimal W u v J hf) (P.entersOnce W u v J hf) (P.leavesOnce W u v J hf)
  rw [show (Q.arcs.map (f J)).sum = _ from Q.cut_cost G (↑J : Set V) (D.weight J)]
  let T : Set V := ↑J
  have hc' : (Q.crossings G T : ℝ) + (Q.crossings G Tᶜ : ℝ) +
      (if u.1 ∈ J then 1 else 0) + (if v.1 ∈ J then 1 else 0) =
        if (T ∩ Q.vertices).Nonempty then 2 else 0 := by
    have he := congrArg (fun n : ℕ => (n : ℝ)) hc
    simpa only [T, Finset.mem_coe, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] using he
  calc
    _ = ((Q.crossings G T : ℝ) + (Q.crossings G Tᶜ : ℝ) +
      (if u.1 ∈ J then 1 else 0) + (if v.1 ∈ J then 1 else 0)) * D.weight J := by
        dsimp [T]
        split_ifs <;> ring
    _ = _ := by
      rw [hc']
      change (if (T ∩ Q.vertices).Nonempty then (2 : ℝ) else 0) * D.weight J =
        if (T ∩ Q.vertices).Nonempty then 2 * D.weight J else 0
      split_ifs <;> ring


def StronglyLaminar.regionCoverage (D : G.StronglyLaminar) (W : Finset V) (B : G.Backbone) : ℝ :=
  ∑ J ∈ ATSP.descendants D.family W,
    if ((↑J : Set V) ∩ B.vertices).Nonempty then 2 * D.weight J else 0

def LaminarPaths.augmentedCost [Fintype V] (D : G.StronglyLaminar)
    (P : G.LaminarPaths D.family) (W : {W : Finset V // W ∈ D.family ∨ W = Finset.univ})
    (u v : ↥(W.1 : Set V)) : ℝ :=
  D.endpointWeight G W.1 u.1 + multisetCost (D.arcCost G) (P.path W u v).counts +
    D.endpointWeight G W.1 v.1

theorem StronglyLaminar.endpointWeight_nonneg (D : G.StronglyLaminar) (W : Finset V) (v : V) :
    0 ≤ D.endpointWeight G W v := by
  unfold StronglyLaminar.endpointWeight
  apply Finset.sum_nonneg
  intro J hJ
  split
  · exact (D.positive J (Finset.mem_filter.mp hJ).1).le
  · exact le_rfl

theorem StronglyLaminar.arcCost_nonneg (D : G.StronglyLaminar) (a : A) :
    0 ≤ D.arcCost G a := by
  unfold StronglyLaminar.arcCost
  apply Finset.sum_nonneg
  intro J hJ
  split
  · exact (D.positive J hJ).le
  · exact le_rfl

/-- The maximum-diameter seed is the concatenation of the two fixed
canonical paths at a maximizing pair of ports. -/
theorem LaminarPaths.diameter_seed [Fintype V] (D : G.StronglyLaminar)
    (P : G.LaminarPaths D.family)
    (W : {W : Finset V // W ∈ D.family ∨ W = Finset.univ}) (hW : W.1.Nonempty) :
    ∃ (d : ℝ) (B : G.Backbone),
      (∃ u v, P.augmentedCost G D W u v = d) ∧
      (∀ u v, P.augmentedCost G D W u v ≤ d) ∧ 0 ≤ d ∧
      B.vertices ⊆ (↑W.1 : Set V) ∧ G.inside B.arcs (↑W.1 : Set V) ∧
      multisetCost (D.arcCost G) B.arcs ≤ 2 * d ∧
      d ≤ D.regionCoverage G W.1 B := by
  let T := ↥(W.1 : Set V)
  letI : Fintype T := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := hW
  obtain ⟨⟨u, v⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (T × T))
    (fun p => P.augmentedCost G D W p.1 p.2)
    ⟨(⟨w, hw⟩, ⟨w, hw⟩), Finset.mem_univ _⟩
  let d := P.augmentedCost G D W u v
  let Q := (P.path W u v).append (P.path W v u)
  have hQ : Q.vertices ⊆ (↑W.1 : Set V) := by
    unfold Q
    rw [Walk.vertices_append]
    exact Set.union_subset (P.inside W u v) (P.inside W v u)
  let B : G.Backbone := {
    arcs := Q.counts
    root := u.1
    balanced := Q.balanced
    connected := by
      intro z hz
      obtain ⟨a, ha, he⟩ := hz
      have hEnds := Q.endpoints_mem ((Q.counts_pos _).1 ha)
      apply Q.weakReach_of_counts_le (fun _ => le_rfl)
      exact he.elim (fun h => h ▸ hEnds.1) (fun h => h ▸ hEnds.2)
  }
  have hn {z t : T} : 0 ≤ multisetCost (D.arcCost G) (P.path W z t).counts :=
    Finset.sum_nonneg fun a _ => mul_nonneg (D.arcCost_nonneg G a) (by positivity)
  have hp (z t : T) : multisetCost (D.arcCost G) (P.path W z t).counts ≤ P.augmentedCost G D W z t := by
    unfold LaminarPaths.augmentedCost
    linarith [D.endpointWeight_nonneg G W.1 z.1, D.endpointWeight_nonneg G W.1 t.1]
  refine ⟨d, B, ⟨u, v, rfl⟩, fun z t => hmax (z, t) (Finset.mem_univ _),
    hn.trans (hp u v), ?_, Q.inside hQ, ?_, ?_⟩
  · intro z hz
    rcases hz with rfl | ⟨a, ha, he⟩
    · exact u.2
    · have hEnds := Q.endpoints_mem ((Q.counts_pos _).mp ha)
      exact he.elim (fun h => h ▸ hQ hEnds.1) (fun h => h ▸ hQ hEnds.2)
  · change multisetCost (D.arcCost G) Q.counts ≤ 2 * d
    rw [Walk.counts_append, multisetCost_add]
    linarith [hp u v, (hp v u).trans (hmax (v, u) (Finset.mem_univ _))]
  · dsimp [d, LaminarPaths.augmentedCost]
    rw [P.coverage_identity G D W u v]
    unfold StronglyLaminar.regionCoverage
    refine Finset.sum_le_sum fun J hJ => ?_
    split
    · rename_i hm
      obtain ⟨z, hz, hzP⟩ := hm
      have hzQ : z ∈ Q.vertices := by
        unfold Q
        rw [Walk.vertices_append]
        exact Or.inl hzP
      have hzB : z ∈ B.vertices := by
        have hmem := (Q.mem_vertexList z).mpr hzQ
        rw [Q.vertexList_eq_heads] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inl rfl
        · obtain ⟨a, ha, he⟩ := List.mem_map.mp hmem
          exact Or.inr ⟨a, (Q.counts_pos a).mpr ha, Or.inr he⟩
      exact le_of_eq (if_pos (show ((↑J : Set V) ∩ B.vertices).Nonempty from ⟨z, hz, hzB⟩)).symm
    · split
      · exact mul_nonneg (by norm_num) (D.positive J (Finset.mem_filter.mp hJ).1).le
      · exact le_rfl


def StronglyLaminar.regionVolume (D : G.StronglyLaminar) (W : Finset V) : ℝ :=
  ATSP.volume D.family (fun J => 2 * D.weight J) W

def Backbone.vertexFinset [Fintype V] (B : G.Backbone) : Finset V :=
  Finset.univ.filter (· ∈ B.vertices)

/-- The actual inherited backbone determines the missed children and their
partition of the volume of a region. -/
theorem StronglyLaminar.volume_partition [Fintype V] (D : G.StronglyLaminar) (W : Finset V)
    (B : G.Backbone) :
    D.regionVolume G W = D.regionCoverage G W B +
      ∑ L ∈ ATSP.children D.family W (B.vertexFinset G), (2 * D.weight L + D.regionVolume G L) := by
  have h : ATSP.coverage D.family (fun J => 2 * D.weight J) W (B.vertexFinset G) =
      D.regionCoverage G W B := by
    unfold ATSP.coverage StronglyLaminar.regionCoverage
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro J _
    have hiff : ¬ Disjoint (B.vertexFinset G) J ↔ ((↑J : Set V) ∩ B.vertices).Nonempty := by
      constructor
      · intro hn
        by_contra he
        apply hn
        exact Finset.disjoint_left.mpr fun v hv hvJ => he ⟨v, hvJ, (Finset.mem_filter.mp hv).2⟩
      · rintro ⟨v, hvJ, hvB⟩ hd
        exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩) hvJ
    by_cases hs : ((↑J : Set V) ∩ B.vertices).Nonempty
    · simp only [if_pos hs, if_pos (hiff.mpr hs)]
    · simp only [if_neg hs, if_neg (fun hn => hs (hiff.mp hn))]
  exact h ▸ ATSP.laminar_partition D.laminar (fun J => 2 * D.weight J) W (B.vertexFinset G)

theorem StronglyLaminar.volume_nonneg (D : G.StronglyLaminar) (W : Finset V) :
    0 ≤ D.regionVolume G W := by
  apply Finset.sum_nonneg
  intro J hJ
  exact mul_nonneg (by norm_num) (D.positive J (Finset.mem_filter.mp hJ).1).le

theorem StronglyLaminar.zero_volume_no_descendants (D : G.StronglyLaminar) (W : Finset V)
    (h : D.regionVolume G W = 0) : ATSP.descendants D.family W = ∅ := by
  by_contra! hn
  obtain ⟨J, hJ⟩ := hn
  have hle : 2 * D.weight J ≤ D.regionVolume G W :=
    Finset.single_le_sum (f := fun L => 2 * D.weight L)
      (fun L hL => mul_nonneg (by norm_num) (D.positive L (Finset.mem_filter.mp hL).1).le) hJ
  linarith [D.positive J (Finset.mem_filter.mp hJ).1]


end

end ATSP.Network
