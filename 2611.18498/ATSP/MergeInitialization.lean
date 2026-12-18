import ATSP.MergePrices
import Mathlib.Data.Fintype.List

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} {G : Network V A}

private theorem Walk.eq_of_arc_labels {u v : V} (P : G.Walk u v)
    {s t : V} (Q : G.Walk s t) (hu : u = s) (h : P.arcs = Q.arcs) :
    ∃ hv : v = t, (show G.Walk s t from hu ▸ hv ▸ P) = Q := by
  induction P generalizing s t with
  | nil u =>
    cases Q with
    | nil s =>
      subst s
      exact ⟨rfl, rfl⟩
    | cons a Q => simp [Walk.arcs] at h
  | cons a P ih =>
    cases Q with
    | nil s => simp [Walk.arcs] at h
    | cons b Q =>
      obtain ⟨rfl, he⟩ := List.cons.inj h
      obtain ⟨rfl, htail⟩ := ih Q rfl he
      exact ⟨rfl, congrArg (Walk.cons a) htail⟩

variable [Fintype V] [Fintype A] (G)

omit [Fintype V] in
private theorem local_merge_arc_nodup {B : G.Backbone} {D : G.MergeCoverInput B}
    {C : G.Circuit} (h : G.LocalMergeCircuit B D C) : C.2.arcs.Nodup := by
  have hv := h.2.1
  rw [C.2.vertexList_eq_heads] at hv
  exact List.Nodup.of_map _ hv

/-- Only finitely many labelled simple local circuits exist. Repeated
copies of one circuit are unnecessary in an initialization: they do not
change its support or maximum price and only increase its cost. -/
instance finiteLocalMergeCircuits (B : G.Backbone) (D : G.MergeCoverInput B) :
    Finite {C // G.LocalMergeCircuit B D C} := by
  let labels (C : {C // G.LocalMergeCircuit B D C}) : V × {L : List A // L.Nodup} :=
    (C.1.1, ⟨C.1.2.arcs, local_merge_arc_nodup G C.2⟩)
  apply Finite.of_injective labels
  rintro ⟨⟨u, P⟩, hp⟩ ⟨⟨v, Q⟩, hq⟩ he
  have huv : u = v := congrArg Prod.fst he
  subst v
  have harcs : P.arcs = Q.arcs := congrArg (fun x => x.2.1) he
  obtain ⟨_, hPQ⟩ := P.eq_of_arc_labels Q rfl harcs
  exact Subtype.ext (congrArg (fun R => (⟨u, R⟩ : G.Circuit)) hPQ)

noncomputable section

variable {B : G.Backbone} {D : G.MergeCoverInput B}

abbrev InitializationBlock := Finset V × Finset {C // G.LocalMergeCircuit B D C}

def InitializationBlock.counts (W : G.InitializationBlock (B := B) (D := D)) : A → ℕ :=
  ∑ P ∈ W.2, P.1.counts

/-- A block of the initialization is a nonempty connected set with its
stored local circuits. An isolated vertex uses the empty circuit set. -/
def InitializationBlock.Valid (W : G.InitializationBlock (B := B) (D := D)) : Prop :=
  W.1.Nonempty ∧ (∀ v ∈ W.1, v ∉ B.vertices) ∧
    (∀ P ∈ W.2, P.1.2.vertices ⊆ (↑W.1 : Set V)) ∧
    ∀ u ∈ W.1, ∀ v ∈ W.1, G.weakReach (W.counts G) u v


def InitializationBlock.priceValues (baseline : V → ℝ) (price : A × A → ℝ)
    (W : G.InitializationBlock (B := B) (D := D)) (v : V) : Finset ℝ :=
  insert (baseline v) (((W.2.biUnion fun P => P.1.passages.toFinset).filter
    (fun p => G.head p.1 = v)).image price)

def InitializationBlock.price (baseline : V → ℝ) (price : A × A → ℝ)
    (W : G.InitializationBlock (B := B) (D := D)) (v : V) : ℝ :=
  (W.priceValues G baseline price v).max' ⟨baseline v, Finset.mem_insert_self ..⟩

def InitializationBlock.effectiveCost (price : A × A → ℝ)
    (W : G.InitializationBlock (B := B) (D := D)) : ℝ :=
  ∑ P ∈ W.2, G.passageCost price P.1

def InitializationBlock.slack (rate : ℝ) (baseline : V → ℝ) (price : A × A → ℝ)
    (W : G.InitializationBlock (B := B) (D := D)) : ℝ :=
  (∑ v ∈ W.1, rate * W.price G baseline price v) - W.effectiveCost G price

structure MergeInitialization (B : G.Backbone) (D : G.MergeCoverInput B)
    (rate : ℝ) (baseline : V → ℝ) (price : A × A → ℝ) where
  blocks : Finset (G.InitializationBlock (B := B) (D := D))
  valid : ∀ W ∈ blocks, W.Valid G
  disjoint : (↑blocks : Set (G.InitializationBlock (B := B) (D := D))).PairwiseDisjoint Prod.fst
  covers : ∀ v ∉ B.vertices, ∃ W ∈ blocks, v ∈ W.1
  nonnegative : ∀ W ∈ blocks, 0 ≤ W.slack G rate baseline price

instance finiteMergeInitialization (rate : ℝ) (baseline : V → ℝ) (price : A × A → ℝ) :
    Finite (G.MergeInitialization B D rate baseline price) := by
  letI : Fintype {C // G.LocalMergeCircuit B D C} := Fintype.ofFinite _
  apply Finite.of_injective (MergeInitialization.blocks (G := G) (B := B) (D := D)
    (rate := rate) (baseline := baseline) (price := price))
  rintro ⟨S, hS, hs, hcs, hn⟩ ⟨T, hT, ht, hct, hm⟩ he
  cases he
  rfl

def MergeInitialization.potential {rate : ℝ} {baseline : V → ℝ} {price : A × A → ℝ}
    (S : G.MergeInitialization B D rate baseline price) (n : ℕ) : ℝ :=
  ∑ W ∈ S.blocks, (W.slack G rate baseline price) ^ n


private theorem complete_initialization (rate : ℝ) (baseline : V → ℝ) (price : A × A → ℝ)
    (hrate : 0 ≤ rate) (hbase : ∀ v, 0 ≤ baseline v)
    (blocks : Finset (G.InitializationBlock (B := B) (D := D)))
    (hvalid : ∀ W ∈ blocks, W.Valid G)
    (hdisjoint : (↑blocks : Set (G.InitializationBlock (B := B) (D := D))).PairwiseDisjoint Prod.fst)
    (hslack : ∀ W ∈ blocks, 0 ≤ W.slack G rate baseline price) :
    ∃ S : G.MergeInitialization B D rate baseline price, blocks ⊆ S.blocks := by
  let singleton (v : V) : G.InitializationBlock (B := B) (D := D) := ({v}, ∅)
  let outside := Finset.univ.filter (fun v => v ∉ B.vertices ∧ ∀ W ∈ blocks, v ∉ W.1)
  let s := outside.image singleton
  have hm (v : V) (hv : v ∉ B.vertices) (hmiss : ∀ W ∈ blocks, v ∉ W.1) : singleton v ∈ s :=
    Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hmiss⟩, rfl⟩
  let S : G.MergeInitialization B D rate baseline price := {
    blocks := blocks ∪ s
    valid := by
      intro W hW
      rcases Finset.mem_union.mp hW with hW | hW
      · exact hvalid W hW
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hW
      have hv' := (Finset.mem_filter.mp hv).2.1
      refine ⟨Finset.singleton_nonempty _, ?_, by simp [singleton], ?_⟩
      · intro w hw
        have he : w = v := Finset.mem_singleton.mp hw
        exact he ▸ hv'
      · intro u hu w hw
        have hu' : u = v := Finset.mem_singleton.mp hu
        have hw' : w = v := Finset.mem_singleton.mp hw
        subst u
        subst w
        exact .refl
    disjoint := by
      intro W hW T hT hne
      rcases Finset.mem_union.mp hW with hW | hW <;> rcases Finset.mem_union.mp hT with hT | hT
      · exact hdisjoint hW hT hne
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
        exact Finset.disjoint_singleton_right.mpr ((Finset.mem_filter.mp hv).2.2 W hW)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hW
        exact Finset.disjoint_singleton_left.mpr ((Finset.mem_filter.mp hv).2.2 T hT)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hT
        exact Finset.disjoint_singleton.mpr (fun h => hne (congrArg singleton h))
    covers := by
      intro v hv
      by_cases h : ∃ W ∈ blocks, v ∈ W.1
      · obtain ⟨W, hW, hw⟩ := h
        exact ⟨W, Finset.mem_union_left _ hW, hw⟩
      · push Not at h
        exact ⟨singleton v, Finset.mem_union_right _ (hm v hv h), Finset.mem_singleton_self _⟩
    nonnegative := by
      intro W hW
      rcases Finset.mem_union.mp hW with hW | hW
      · exact hslack W hW
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hW
      change 0 ≤ (∑ w ∈ ({v} : Finset V), rate *
        (singleton v).price G baseline price w) - ∑ P ∈ (∅ : Finset {C // G.LocalMergeCircuit B D C}),
          G.passageCost price P.1
      simp only [Finset.sum_singleton, Finset.sum_empty, sub_zero]
      have h : (singleton v).price G baseline price v = baseline v := by
        unfold InitializationBlock.price InitializationBlock.priceValues
        simp [singleton]
      rw [h]
      exact mul_nonneg hrate (hbase v) }
  exact ⟨S, Finset.subset_union_left⟩

/-- Without a bound on the running time, one may maximize the manuscript's
potential directly over finite initializations. Its nonempty domain
contains the singleton initialization. -/
theorem merge_maximal_initialization (rate : ℝ) (baseline : V → ℝ) (price : A × A → ℝ)
    (hrate : 0 ≤ rate) (hbase : ∀ v, 0 ≤ baseline v) (n : ℕ) :
    ∃ S : G.MergeInitialization B D rate baseline price, ∀ T : G.MergeInitialization B D rate baseline price,
      T.potential G n ≤ S.potential G n := by
  obtain ⟨S, -⟩ := G.complete_initialization (B := B) (D := D) rate baseline price hrate hbase ∅
    (by simp) (by simp) (by simp)
  letI : Fintype (G.MergeInitialization B D rate baseline price) := Fintype.ofFinite _
  obtain ⟨M, -, hM⟩ := Finset.exists_max_image Finset.univ
    (fun T : G.MergeInitialization B D rate baseline price => T.potential G n)
    ⟨S, Finset.mem_univ _⟩
  exact ⟨M, fun T => hM T (Finset.mem_univ _)⟩


omit [Fintype V] in
theorem InitializationBlock.price_mono (baseline : V → ℝ) (price : A × A → ℝ)
    {W T : G.InitializationBlock (B := B) (D := D)} (h : W.2 ⊆ T.2) (v : V) :
    W.price G baseline price v ≤ T.price G baseline price v := by
  apply Finset.le_max'
  have hs : W.priceValues G baseline price v ⊆ T.priceValues G baseline price v := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Finset.mem_insert_self ..
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hP, hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨C, hC, hm⟩ := Finset.mem_biUnion.mp hP
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨C, h hC, hm⟩, hv⟩, rfl⟩)
  exact hs (Finset.max'_mem _ _)

/-- A candidate that triggers a restart cannot exist in a maximum-potential
initialization. This is the replacement by the candidate and the touched
objects whose slack pays for their overlap, followed by empty singletons. -/
theorem MergeInitialization.no_restart
    {rate : ℝ} {baseline : V → ℝ} {price : A × A → ℝ}
    (S : G.MergeInitialization B D rate baseline price) (n : ℕ)
    (hmax : ∀ T : G.MergeInitialization B D rate baseline price, T.potential G n ≤ S.potential G n)
    (hrate : 0 ≤ rate) (hbase : ∀ v, 0 ≤ baseline v)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hn : 0 < n) (hscale : 1 ≤ (n : ℝ) * (ε / 2))
    (I C : G.InitializationBlock (B := B) (D := D)) (hI : I ∈ S.blocks)
    (hC : C.Valid G) (hmeet : ¬ Disjoint C.1 I.1)
    (horder : ∀ T ∈ S.blocks, ¬ Disjoint C.1 T.1 →
      T.slack G rate baseline price ≤ I.slack G rate baseline price)
    (hcircuits : ∀ T ∈ S.blocks, T ≠ I → Disjoint C.2 T.2) :
    C.slack G rate baseline price ≤ I.slack G rate baseline price +
      ε * (∑ v ∈ C.1 \ I.1, rate * C.price G baseline price v) := by
  classical
  by_contra! htrigger
  let T := S.blocks.filter fun W => W ≠ I ∧ ¬ Disjoint C.1 W.1
  let U := S.blocks.filter fun W => Disjoint C.1 W.1
  let σ := fun W : G.InitializationBlock (B := B) (D := D) => W.slack G rate baseline price
  let f (W : G.InitializationBlock (B := B) (D := D)) (v : V) :=
    rate * W.price G baseline price v
  let t (W : G.InitializationBlock (B := B) (D := D)) := ∑ v ∈ C.1 ∩ W.1, f C v
  let J := T.filter fun W => t W ≤ σ W
  let Wset := J.biUnion Prod.fst
  let Wcircuits := J.biUnion Prod.snd
  let C' : G.InitializationBlock (B := B) (D := D) := (C.1 ∪ Wset, C.2 ∪ Wcircuits)
  have hTs : T ⊆ S.blocks := Finset.filter_subset _ _
  have hUs : U ⊆ S.blocks := Finset.filter_subset _ _
  have hJs : J ⊆ S.blocks := (Finset.filter_subset _ _).trans hTs
  have hJT : J ⊆ T := Finset.filter_subset _ _
  have hI' : I ∉ T ∪ U := by simp [T, U, hmeet]
  have hdisjTU : Disjoint T U := Finset.disjoint_left.mpr fun W ht hu =>
    (Finset.mem_filter.mp ht).2.2 (Finset.mem_filter.mp hu).2
  have hTpart : S.blocks = insert I (T ∪ U) := by
    ext W
    by_cases hW : W = I
    · subst W
      simp [hI]
    · by_cases hd : Disjoint C.1 W.1 <;> simp [T, U, hW, hd]
  have hJdisj : (↑J : Set (G.InitializationBlock (B := B) (D := D))).PairwiseDisjoint Prod.fst :=
    fun W hW Z hZ he => S.disjoint (hJs hW) (hJs hZ) he
  have hTdisj : (↑T : Set (G.InitializationBlock (B := B) (D := D))).PairwiseDisjoint
      (fun W => C.1 ∩ W.1) := by
    intro W hW Z hZ hne
    exact (S.disjoint (hTs hW) (hTs hZ) hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hTcover : T.biUnion (fun W => C.1 ∩ W.1) = C.1 \ I.1 := by
    ext v
    constructor
    · intro hv
      obtain ⟨W, hW, hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hvC, hvW⟩ := Finset.mem_inter.mp hv
      have hne := (Finset.mem_filter.mp hW).2.1
      exact Finset.mem_sdiff.mpr ⟨hvC, fun hvI =>
        Finset.disjoint_left.mp (S.disjoint (hTs hW) hI hne) hvW hvI⟩
    · intro hv
      obtain ⟨hvC, hvI⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨W, hW, hvW⟩ := S.covers v (hC.2.1 v hvC)
      have hn : W ≠ I := fun he => hvI (he ▸ hvW)
      have hd : ¬ Disjoint C.1 W.1 := fun h => Finset.disjoint_left.mp h hvC hvW
      exact Finset.mem_biUnion.mpr ⟨W, Finset.mem_filter.mpr ⟨hW, hn, hd⟩, Finset.mem_inter.mpr ⟨hvC, hvW⟩⟩
  have hoverlap : (∑ W ∈ T, t W) = ∑ v ∈ C.1 \ I.1, f C v := by
    rw [← hTcover, Finset.sum_biUnion hTdisj]
  have hnewC : C.2 ⊆ C'.2 := Finset.subset_union_left
  have hnewJ (W) (hW : W ∈ J) : W.2 ⊆ C'.2 :=
    fun P hp => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨W, hW, hp⟩)
  have hcounts {W Z : G.InitializationBlock (B := B) (D := D)} (h : W.2 ⊆ Z.2) (a : A) :
      W.counts G a ≤ Z.counts G a := by
    unfold InitializationBlock.counts
    simp only [Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
  have hC' : C'.Valid G := by
    refine ⟨hC.1.mono Finset.subset_union_left, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hC.2.1 v hv
      obtain ⟨W, hW, hv⟩ := Finset.mem_biUnion.mp hv
      exact (S.valid W (hJs hW)).2.1 v hv
    · intro P hp v hv
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Finset.mem_union_left _ (hC.2.2.1 P hp hv)
      obtain ⟨W, hW, hp⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨W, hW, (S.valid W (hJs hW)).2.2.1 P hp hv⟩)
    · obtain ⟨r, hr⟩ := hC.1
      have hReach (v : V) (hv : v ∈ C'.1) : G.weakReach (C'.counts G) r v := by
        rcases Finset.mem_union.mp hv with hv | hv
        · exact G.weakReach_mono (hcounts hnewC) (hC.2.2.2 r hr v hv)
        obtain ⟨W, hW, hv⟩ := Finset.mem_biUnion.mp hv
        have ht := (Finset.mem_filter.mp (hJT hW)).2.2
        obtain ⟨z, hzC, hzW⟩ : ∃ z ∈ C.1, z ∈ W.1 := by
          by_contra! hn
          exact ht (Finset.disjoint_left.mpr hn)
        exact (G.weakReach_mono (hcounts hnewC) (hC.2.2.2 r hr z hzC)).trans
          (G.weakReach_mono (hcounts (hnewJ W hW)) ((S.valid W (hJs hW)).2.2.2 z hzW v hv))
      exact fun u hu v hv => (G.weakReach_symm (hReach u hu)).trans (hReach v hv)
  have hdisjUC (W) (hW : W ∈ U) : Disjoint C'.1 W.1 := by
    refine Finset.disjoint_left.mpr fun v hv hvW => ?_
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hW).2 hv hvW
    obtain ⟨Z, hZ, hvZ⟩ := Finset.mem_biUnion.mp hv
    have hn : Z ≠ W := fun h => Finset.disjoint_left.mp hdisjTU (hJT hZ) (h.symm ▸ hW)
    exact Finset.disjoint_left.mp (S.disjoint (hJs hZ) (hUs hW) hn) hvZ hvW
  have hC'n : C' ∉ U := by
    intro h
    obtain ⟨v, hv⟩ := hC'.1
    exact Finset.disjoint_left.mp (hdisjUC _ h) hv hv
  have hJedges : (↑J : Set (G.InitializationBlock (B := B) (D := D))).PairwiseDisjoint Prod.snd := by
    intro W hW Z hZ hne
    apply Finset.disjoint_left.mpr
    intro P hp hq
    have hw := (S.valid W (hJs hW)).2.2.1 P hp P.1.2.start_mem
    have hz := (S.valid Z (hJs hZ)).2.2.1 P hq P.1.2.start_mem
    exact Finset.disjoint_left.mp (hJdisj hW hZ hne) hw hz
  have hCedges : Disjoint C.2 Wcircuits := by
    apply Finset.disjoint_left.mpr
    intro P hp hq
    obtain ⟨W, hW, hq⟩ := Finset.mem_biUnion.mp hq
    exact Finset.disjoint_left.mp (hcircuits W (hJs hW) (Finset.mem_filter.mp (hJT hW)).2.1) hp hq
  have hcost : C'.effectiveCost G price =
      C.effectiveCost G price + ∑ W ∈ J, W.effectiveCost G price := by
    unfold InitializationBlock.effectiveCost
    change (∑ P ∈ C.2 ∪ Wcircuits, G.passageCost price P.1) = _
    rw [Finset.sum_union hCedges, Finset.sum_biUnion hJedges]
  have hJoverlap : J.biUnion (fun W => C.1 ∩ W.1) = C.1 ∩ Wset := by
    ext v
    simp [Wset, Finset.mem_biUnion, and_left_comm, exists_and_left]
  have hJSum : (∑ W ∈ J, t W) = ∑ v ∈ C.1 ∩ Wset, f C v := by
    rw [← hJoverlap, Finset.sum_biUnion (fun W hW Z hZ h => hTdisj (hJT hW) (hJT hZ) h)]
  have hbudget : (∑ v ∈ C.1, f C v) + (∑ W ∈ J, ((∑ v ∈ W.1, f W v) - t W)) ≤
      ∑ v ∈ C'.1, f C' v := by
    have he : C'.1 = (C.1 \ Wset) ∪ Wset := by
      ext v
      simp [C']
    have hdist : Disjoint (C.1 \ Wset) Wset :=
      Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp hv).2
    rw [he, Finset.sum_union hdist, Finset.sum_biUnion hJdisj]
    have hleft : (∑ v ∈ C.1 \ Wset, f C v) ≤ ∑ v ∈ C.1 \ Wset, f C' v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (InitializationBlock.price_mono G baseline price hnewC v) hrate
    have hright : (∑ W ∈ J, ∑ v ∈ W.1, f W v) ≤ ∑ W ∈ J, ∑ v ∈ W.1, f C' v :=
      Finset.sum_le_sum fun W hW => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (InitializationBlock.price_mono G baseline price (hnewJ W hW) v) hrate
    have hs := Finset.sum_inter_add_sum_sdiff C.1 Wset (f C)
    rw [Finset.sum_sub_distrib, hJSum]
    linarith
  have hσ : σ C + (∑ W ∈ J, (σ W - t W)) ≤ σ C' := by
    unfold σ InitializationBlock.slack
    change (∑ v ∈ C.1, f C v) - C.effectiveCost G price +
      (∑ W ∈ J, ((∑ v ∈ W.1, f W v) - W.effectiveCost G price - t W)) ≤
      (∑ v ∈ C'.1, f C' v) - C'.effectiveCost G price
    rw [hcost]
    simp only [Finset.sum_sub_distrib] at hbudget ⊢
    linarith
  have hJs : (∑ W ∈ J, (σ W - t W)) = ∑ W ∈ T, max (σ W - t W) 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h : t W ≤ σ W
    · simp [h]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hgt : σ I + ε * (∑ W ∈ T, t W) + (∑ W ∈ T, max (σ W - t W) 0) < σ C' := by
    rw [hJs] at hσ
    rw [hoverlap]
    linarith
  have ht (W : G.InitializationBlock (B := B) (D := D)) : 0 ≤ t W := by
    apply Finset.sum_nonneg
    intro v _
    exact mul_nonneg hrate ((hbase v).trans
      (Finset.le_max' _ _ (Finset.mem_insert_self ..)))
  have hslack : σ I + (ε / 2) * ((∑ W ∈ T, t W) + ∑ W ∈ T, σ W) < σ C' := by
    have h := ATSP.restart_slack (I := ↥T) (initial := σ I) (new := σ C') (slack := fun W => σ W.1) (overlap := fun W => t W.1)
      hε hε'
    simp only [Finset.univ_eq_attach, Finset.sum_attach] at h
    rw [Finset.sum_attach T (fun W => max (σ W - t W) 0)] at h
    exact h hgt
  have hsum : 0 ≤ (∑ W ∈ T, t W) + ∑ W ∈ T, σ W :=
    add_nonneg (Finset.sum_nonneg fun W _ => ht W)
      (Finset.sum_nonneg fun W hW => S.nonnegative W (hTs hW))
  have hpositive : 0 ≤ σ C' :=
    (add_nonneg (S.nonnegative I hI) (mul_nonneg (by positivity) hsum)).trans hslack.le
  have hpot : (σ I) ^ n + (∑ W ∈ T, (σ W) ^ n) < (σ C') ^ n := by
    have h := ATSP.restart_potential (I := ↥T) (new := σ C') (slack := fun W => σ W.1)
      (base := 0) (overlap := ∑ W ∈ T, t W) hn hε hscale le_rfl (S.nonnegative I hI)
      (Finset.sum_nonneg fun W _ => ht W)
      (fun W => ⟨S.nonnegative W.1 (hTs W.2), horder W.1 (hTs W.2) (Finset.mem_filter.mp W.2).2.2⟩)
    simp only [Finset.univ_eq_attach, Finset.sum_attach, zero_pow (Nat.ne_of_gt hn), add_zero] at h
    rw [Finset.sum_attach T (fun W => σ W ^ n)] at h
    exact h hslack
  have hvalid' (W) (hW : W ∈ insert C' U) : W.Valid G := by
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact hC'
    · exact S.valid W (hUs hW)
  have hpair : (↑(insert C' U) : Set (G.InitializationBlock (B := B) (D := D))).PairwiseDisjoint Prod.fst := by
    intro W hW Z hZ hne
    rcases Finset.mem_insert.mp hW with rfl | hW <;> rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact (hne rfl).elim
    · exact hdisjUC _ hZ
    · exact (hdisjUC _ hW).symm
    · exact S.disjoint (hUs hW) (hUs hZ) hne
  have hslack' (W) (hW : W ∈ insert C' U) : 0 ≤ σ W := by
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact hpositive
    · exact S.nonnegative W (hUs hW)
  obtain ⟨S', hS'⟩ := G.complete_initialization rate baseline price hrate hbase
    (insert C' U) hvalid' hpair hslack'
  have hle : (σ C') ^ n + (∑ W ∈ U, (σ W) ^ n) ≤ S'.potential G n := by
    calc
      _ = ∑ W ∈ insert C' U, (σ W) ^ n := (Finset.sum_insert hC'n).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS'
        (fun W hW _ => pow_nonneg (S'.nonnegative W hW) _)
  have he : S.potential G n = (σ I) ^ n + ((∑ W ∈ T, (σ W) ^ n) + ∑ W ∈ U, (σ W) ^ n) := by
    unfold MergeInitialization.potential
    rw [hTpart, Finset.sum_insert hI', Finset.sum_union hdisjTU]
  linarith [hmax S']


end
end ATSP.Network
