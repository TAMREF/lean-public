import ATSP.MergeInitialization
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)
variable {B : G.Backbone} {D : G.MergeCoverInput B}

noncomputable section

local notation "LocalCircuit" => {C // G.LocalMergeCircuit B D C}
local notation "Block" => G.InitializationBlock (B := B) (D := D)

private def circuitBlock (C : LocalCircuit) : Block :=
  (C.1.2.vertexList.tail.toFinset, {C})

omit [Fintype V] in
private theorem circuitBlock_vertices (C : LocalCircuit) :
    (↑(G.circuitBlock C).1 : Set V) = C.1.2.vertices := by
  ext v
  constructor
  · intro hv
    have ht : v ∈ C.1.2.vertexList.tail := List.mem_toFinset.mp hv
    exact (C.1.2.mem_vertexList v).mp (List.mem_of_mem_tail ht)
  · intro hv
    obtain ⟨p, hp, he⟩ := C.1.passage_exists C.2.1 hv
    apply List.mem_toFinset.mpr
    rw [← C.1.passage_vertices]
    exact List.mem_map.mpr ⟨p, hp, he⟩

omit [Fintype V] in
private theorem circuitBlock_valid (C : LocalCircuit) : (G.circuitBlock C).Valid G := by
  let W := G.circuitBlock C
  have hv {v : V} : v ∈ W.1 ↔ v ∈ C.1.2.vertices := Set.ext_iff.mp (G.circuitBlock_vertices C) v
  refine ⟨⟨C.1.1, hv.mpr C.1.2.start_mem⟩, fun v hv' => C.2.2.2.1 v (hv.mp hv'), ?_, ?_⟩
  · intro P hP v h
    have he : P = C := Finset.mem_singleton.mp hP
    exact hv.mpr (he ▸ h)
  · intro u hu v hv'
    have hr {w : V} (hw : w ∈ W.1) : G.weakReach (W.counts G) C.1.1 w := by
      apply C.1.2.weakReach_of_counts_le _ (hv.mp hw)
      intro a
      simp [W, circuitBlock, InitializationBlock.counts, Circuit.counts]
    exact (G.weakReach_symm (hr hu)).trans (hr hv')

omit [Fintype V] in
private theorem circuitBlock_passage_price (C : LocalCircuit) (baseline : V → ℝ) (price : A × A → ℝ)
    (hbase : ∀ p, baseline (G.head p.1) ≤ price p)
    (p : A × A) (hp : p ∈ C.1.passages) :
    (G.circuitBlock C).price G baseline price (G.head p.1) = price p := by
  unfold InitializationBlock.price InitializationBlock.priceValues
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbase p
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hq
      have hqC : q ∈ C.1.passages := by simpa [circuitBlock] using hmem
      have hs := C.2.2.1
      rw [← C.1.passage_vertices] at hs
      have hqp := List.inj_on_of_nodup_map hs hqC hp he
      exact le_of_eq (congrArg price hqp)
  · apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,
      Finset.mem_filter.mpr ⟨by simp [circuitBlock, hp], rfl⟩, rfl⟩)

omit [Fintype V] in
private theorem circuitBlock_sum_price (C : LocalCircuit) (baseline : V → ℝ) (price : A × A → ℝ)
    (hbase : ∀ p, baseline (G.head p.1) ≤ price p)
    (f : V → ℝ → ℝ) :
    (∑ v ∈ (G.circuitBlock C).1, f v ((G.circuitBlock C).price G baseline price v)) =
      (C.1.passages.map (fun p => f (G.head p.1) (price p))).sum := by
  let W := G.circuitBlock C
  change (∑ v ∈ C.1.2.vertexList.tail.toFinset, f v (W.price G baseline price v)) = _
  rw [List.sum_toFinset _ C.2.2.1, ← C.1.passage_vertices, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (f (G.head p.1)) (G.circuitBlock_passage_price C baseline price hbase p hp)

private def mergeBlockUnion (I W : Block) : Block := (I.1 ∪ W.1, I.2 ∪ W.2)

omit [Fintype V] in
private theorem blockUnion_valid (I W : Block) (hI : I.Valid G) (hW : W.Valid G)
    (hmeet : ¬ Disjoint I.1 W.1) : (G.mergeBlockUnion I W).Valid G := by
  let T := G.mergeBlockUnion I W
  have hmono {C : Block} (hC : C.2 ⊆ T.2) (a : A) : C.counts G a ≤ T.counts G a := by
    simp only [InitializationBlock.counts, Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => Nat.zero_le _)
  refine ⟨hI.1.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_union.mp hv).elim (hI.2.1 v) (hW.2.1 v)
  · intro P hP v hv
    exact (Finset.mem_union.mp hP).elim
      (fun h => Finset.mem_union_left _ (hI.2.2.1 P h hv))
      (fun h => Finset.mem_union_right _ (hW.2.2.1 P h hv))
  · obtain ⟨z, hzI, hzW⟩ : ∃ z ∈ I.1, z ∈ W.1 := by
      by_contra! hn
      exact hmeet (Finset.disjoint_left.mpr hn)
    have hreach (v : V) (hv : v ∈ T.1) : G.weakReach (T.counts G) z v :=
      (Finset.mem_union.mp hv).elim
        (fun h => G.weakReach_mono (hmono Finset.subset_union_left) (hI.2.2.2 z hzI v h))
        (fun h => G.weakReach_mono (hmono Finset.subset_union_right) (hW.2.2.2 z hzW v h))
    exact fun u hu v hv => (G.weakReach_symm (hreach u hu)).trans (hreach v hv)

private theorem maximal_initialization_prices
    {baseline : V → ℝ} {price : A × A → ℝ} {γ ε θ : ℝ}
    (hγ : 1 < γ) (hε : 0 ≤ ε) (hε' : ε < 1) (hθ : 0 < θ)
    (hbase : ∀ v, 0 ≤ baseline v) (hbasePrice : ∀ p, baseline (G.head p.1) ≤ price p)
    (S : G.MergeInitialization B D (γ / (1 - ε)) baseline price) (n : ℕ)
    (hmax : ∀ T : G.MergeInitialization B D (γ / (1 - ε)) baseline price,
      T.potential G n ≤ S.potential G n)
    (hn : 0 < n) (hscale : 1 ≤ (n : ℝ) * (ε / 2))
    (C : LocalCircuit) (I : Block) (hI : I ∈ S.blocks)
    (hmeet : ¬ Disjoint (G.circuitBlock C).1 I.1)
    (horder : ∀ T ∈ S.blocks, ¬ Disjoint (G.circuitBlock C).1 T.1 →
      T.slack G (γ / (1 - ε)) baseline price ≤ I.slack G (γ / (1 - ε)) baseline price)
    (hnew : ∀ T ∈ S.blocks, C ∉ T.2)
    (idx : V → ℕ) (anchor : G.Circuit → ℕ)
    (hindex : ∀ v ∈ C.1.2.vertices, (idx v = anchor C.1 ↔ v ∈ I.1))
    (raw : ℝ) (hraw : θ * raw ≤ G.passageCost price C.1) :
    raw ≤ (1 / ((γ - 1) * θ)) * I.slack G (γ / (1 - ε)) baseline price ∧
    G.passageCost price C.1 ≤ γ / (γ - 1) * G.anchoredCost idx anchor price C.1 := by
  let rate := γ / (1 - ε)
  have hr : 0 ≤ rate := div_nonneg (by linarith) (by linarith)
  have hγ' : (1 - ε) * rate = γ := by
    dsimp [rate]
    field_simp [show 1 - ε ≠ 0 by linarith]
  let W := G.circuitBlock C
  let U := G.mergeBlockUnion I W
  let b := fun (X : Block) v => X.price G baseline price v
  let σ := fun X : Block => X.slack G rate baseline price
  let m := G.passageCost price C.1
  let atI := ∑ v ∈ W.1 ∩ I.1, b W v
  let away := ∑ v ∈ W.1 \ I.1, b W v
  have hp {X : Block} (v : V) : 0 ≤ b X v :=
    (hbase v).trans (Finset.le_max' _ _ (Finset.mem_insert_self ..))
  have hmn : 0 ≤ m := by
    apply List.sum_nonneg
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact (hbase _).trans (hbasePrice p)
  have hsum : (∑ v ∈ W.1, b W v) = m :=
    G.circuitBlock_sum_price C baseline price hbasePrice (fun _ p => p)
  have hsplit : atI + away = m := (Finset.sum_inter_add_sum_sdiff W.1 I.1 (b W)).trans hsum
  have hat : atI = G.anchoredCost idx anchor price C.1 := by
    have he : W.1 ∩ I.1 = W.1.filter (· ∈ I.1) := by ext v; simp
    unfold atI
    rw [he, Finset.sum_filter]
    change (∑ v ∈ (G.circuitBlock C).1,
        (fun v b => if v ∈ I.1 then b else 0) v ((G.circuitBlock C).price G baseline price v)) = _
    rw [G.circuitBlock_sum_price C baseline price hbasePrice (fun v b => if v ∈ I.1 then b else 0)]
    unfold anchoredCost passageCost
    congr 1
    apply List.map_congr_left
    intro p hp
    have hv : G.head p.1 ∈ C.1.2.vertices := by
      have ha : p.1 ∈ C.1.2.arcs := by
        rw [← C.1.passages_in]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      exact (C.1.2.endpoints_mem ha).2
    by_cases hi : G.head p.1 ∈ I.1
    · simp only [if_pos hi, if_pos ((hindex _ hv).2 hi)]
    · simp only [if_neg hi, if_neg (fun h => hi ((hindex _ hv).1 h))]
  have hWvalid := G.circuitBlock_valid C
  have hUvalid := G.blockUnion_valid I W (S.valid I hI) hWvalid (fun h => hmeet h.symm)
  have hdis (T : Block) (hT : T ∈ S.blocks) : Disjoint W.2 T.2 :=
    Finset.disjoint_singleton_left.mpr (hnew T hT)
  have htests₁ := S.no_restart G n hmax hr hbase hε hε'.le hn hscale I W hI
    hWvalid hmeet horder (fun T hT _ => hdis T hT)
  have hsumW : W.effectiveCost G price = m := by simp [W, circuitBlock, InitializationBlock.effectiveCost, m]
  have hawayW : ∑ v ∈ W.1 \ I.1, rate * W.price G baseline price v = rate * away := (Finset.mul_sum ..).symm
  rw [InitializationBlock.slack, ← Finset.mul_sum] at htests₁
  change rate * (∑ v ∈ W.1, b W v) - W.effectiveCost G price ≤
    σ I + ε * (∑ v ∈ W.1 \ I.1, rate * W.price G baseline price v) at htests₁
  rw [hsum, hsumW, hawayW] at htests₁
  have haway : away ≤ m := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun v _ _ => hp v)
  have htest₁ : (γ - 1) * m ≤ σ I := by
    have h := mul_le_mul_of_nonneg_left haway (mul_nonneg hε hr)
    nlinarith [congrArg (fun a => a * m) hγ']
  have hUdis (T : Block) (hT : T ∈ S.blocks) (hne : T ≠ I) : Disjoint U.2 T.2 := by
    apply Finset.disjoint_left.mpr
    intro P hp hq
    rcases Finset.mem_union.mp hp with hp | hp
    · have hv := (S.valid I hI).2.2.1 P hp P.1.2.start_mem
      have hv' := (S.valid T hT).2.2.1 P hq P.1.2.start_mem
      exact Finset.disjoint_left.mp (S.disjoint hI hT hne.symm) hv hv'
    · exact Finset.disjoint_left.mp (hdis T hT) hp hq
  have hUmeet : ¬ Disjoint U.1 I.1 := by
    intro h
    exact hmeet (h.mono_left Finset.subset_union_right)
  have hUorder (T : Block) (hT : T ∈ S.blocks) (h : ¬ Disjoint U.1 T.1) : σ T ≤ σ I := by
    by_cases he : T = I
    · rw [he]
    · apply horder T hT
      intro hd
      apply h
      exact Finset.disjoint_left.mpr (fun v hv hvt => (Finset.mem_union.mp hv).elim
        (fun hvi => Finset.disjoint_left.mp (S.disjoint hI hT (Ne.symm he)) hvi hvt)
        (fun hvw => Finset.disjoint_left.mp hd hvw hvt))
  have htests₂ := S.no_restart G n hmax hr hbase hε hε'.le hn hscale I U hI
    hUvalid hUmeet hUorder hUdis
  let uOut := ∑ v ∈ U.1 \ I.1, rate * b U v
  have hUcost : U.effectiveCost G price = I.effectiveCost G price + m := by
    unfold U mergeBlockUnion InitializationBlock.effectiveCost
    rw [Finset.sum_union (hdis I hI).symm]
    simp [W, circuitBlock, m]
  have hUbudget : (∑ v ∈ I.1, rate * b I v) + uOut ≤ ∑ v ∈ U.1, rate * b U v := by
    have hh := Finset.sum_inter_add_sum_sdiff U.1 I.1 (fun v => rate * b U v)
    have he : U.1 ∩ I.1 = I.1 := Finset.inter_eq_right.mpr Finset.subset_union_left
    rw [he] at hh
    rw [← hh]
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (InitializationBlock.price_mono G baseline price (W := I) (T := U) Finset.subset_union_left v) hr) le_rfl
  have hlo : σ I + uOut - m ≤ σ U := by
    unfold σ InitializationBlock.slack
    rw [hUcost]
    change (∑ v ∈ I.1, rate * b I v) - I.effectiveCost G price + uOut - m ≤
      (∑ v ∈ U.1, rate * b U v) - (I.effectiveCost G price + m)
    linarith
  have hawayU : rate * away ≤ uOut := by
    unfold uOut away
    rw [Finset.mul_sum, show U.1 \ I.1 = W.1 \ I.1 by ext v; simp [U, mergeBlockUnion]; tauto]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (InitializationBlock.price_mono G baseline price (W := W) (T := U) Finset.subset_union_right v) hr
  have htest₂ : γ * away ≤ m := by
    change σ U ≤ σ I + ε * uOut at htests₂
    have he : (1 - ε) * uOut ≤ m := by linarith
    calc
      _ = (1 - ε) * (rate * away) := by rw [← mul_assoc, hγ']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hawayU (by linarith)).trans he
  change θ * raw ≤ m at hraw
  rw [← hsplit] at hraw htest₁ htest₂
  obtain ⟨hr, hp⟩ := ATSP.failed_restart_tests hγ hθ hraw htest₁ htest₂
  refine ⟨hr, ?_⟩
  change m ≤ _
  rw [← hat, ← hsplit]
  exact hp


set_option maxHeartbeats 800000 in
/-- The merging theorem on the labelled quotient. All retained circuits and
the terminal split cover come from the proved cover and merge procedures.
The local bound holds for the maximum over all final passages, since it
holds for any envelope that bounds the retained local prices and baselines. -/
theorem merge_with_stored_passages (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (rounding : BoundedCirculationRounding) (B : G.Backbone) (D : G.MergeCoverInput B)
    (γ ε θ : ℝ) (hγ : 1 < γ) (hε : 0 < ε) (hε' : ε < 1) (hθ : 0 < θ)
    (hr : 1 / ((γ - 1) * θ) ≤ 1)
    (rawPrice baseline : V → ℝ) (price : A × A → ℝ)
    (hrawNonneg : ∀ v, 0 ≤ rawPrice v)
    (hbaseline : ∀ v, θ * rawPrice v ≤ baseline v)
    (hprice : ∀ p, baseline (G.head p.1) ≤ price p ∧ price p ≤ rawPrice (G.head p.1))
    (hzero : ∀ p, G.head p.1 ∉ D.designated → price p ≤ 0) :
    ∃ (H C : List G.Circuit) (back : List G.coverSplit.Circuit),
      let F := coverProjection (back.map Circuit.counts).sum + (C.map Circuit.counts).sum
      (∀ P ∈ H ++ C, G.LocalMergeCircuit B D P) ∧
      (∀ v, G.weakReach (B.arcs + ((H.map Circuit.counts).sum + F)) B.root v) ∧
      (∀ v ∈ D.designated, G.indegree F v ≤ 4 ∧
        ((∀ w ∈ B.vertices, ¬ G.weakReach F v w) → G.indegree F v ≤ 2)) ∧
      multisetCost D.objective F ≤ 2 * cost D.objective (fun a => (D.x a : ℝ)) ∧
      (∀ e, 0 < (back.map Circuit.counts).sum e → G.CoverSplitAllowed D.x D.rank B.vertices e) ∧
      ∀ maxPrice : V → ℝ, (∀ v, baseline v ≤ maxPrice v) →
        (∀ P ∈ H, ∀ p ∈ P.passages, price p ≤ maxPrice (G.head p.1)) →
        (H.map (G.passageCost price)).sum ≤ mergingCoefficient γ ε θ * ∑ v, maxPrice v := by
  classical
  let rate := γ / (1 - ε)
  let r := 1 / ((γ - 1) * θ)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrate : 0 ≤ rate := div_nonneg (by linarith) (by linarith)
  have hb0 (v : V) : 0 ≤ baseline v := (mul_nonneg hθ.le (hrawNonneg v)).trans (hbaseline v)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn0 : 0 < n := by
    have h : 0 < (n : ℝ) := (div_pos (by norm_num) hε).trans hn
    exact_mod_cast h
  have hscale : 1 ≤ (n : ℝ) * (ε / 2) := by
    have h := (div_lt_iff₀ hε).mp hn
    nlinarith
  obtain ⟨S, hS⟩ := G.merge_maximal_initialization (B := B) (D := D) rate baseline price hrate hb0 n
  let W := ↥S.blocks
  let σ (X : W) := X.1.slack G rate baseline price
  let code₀ := Fintype.equivFin W
  let ordered (X : W) : ℝ ×ₗ ℕ := toLex (-(σ X), (code₀ X).val)
  have hinj : Function.Injective ordered := by
    intro X Y he
    apply code₀.injective
    exact Fin.ext (congrArg (fun a => (ofLex a).2) he)
  let values := Finset.univ.image ordered
  let value (X : W) : ↥values := ⟨ordered X, Finset.mem_image.mpr ⟨X, Finset.mem_univ _, rfl⟩⟩
  let codes := (values.orderIsoOfFin rfl).symm
  let key (X : W) := (codes (value X)).val + 1
  have hkey (X : W) : 0 < key X := Nat.zero_lt_succ _
  have hinjKey : Function.Injective key := fun X Y h =>
    hinj (congrArg Subtype.val (codes.injective (Fin.ext (Nat.succ.inj h))))
  have hσ (X Y : W) (h : key X ≤ key Y) : σ Y ≤ σ X := by
    have he : codes (value X) ≤ codes (value Y) := Nat.le_of_succ_le_succ h
    have ho : ordered X ≤ ordered Y := codes.le_iff_le.mp he
    exact neg_le_neg_iff.mp ((Prod.Lex.toLex_le_toLex'.mp ho).1)
  have hex (i : ℕ) (hi : 0 < i) (hcap : i ≤ values.card) : ∃ X, key X = i := by
    let a : Fin values.card := ⟨i - 1, by omega⟩
    obtain ⟨X, -, he⟩ := Finset.mem_image.mp (codes.symm a).2
    have he' : value X = codes.symm a := Subtype.ext he
    refine ⟨X, ?_⟩
    dsimp [key]
    rw [he', codes.apply_symm_apply]
    change i - 1 + 1 = i
    omega
  let owner (v : V) (hv : v ∉ B.vertices) : W :=
    ⟨Classical.choose (S.covers v hv), (Classical.choose_spec (S.covers v hv)).1⟩
  have howner (v : V) (hv : v ∉ B.vertices) : v ∈ (owner v hv).1.1 :=
    (Classical.choose_spec (S.covers v hv)).2
  let idx (v : V) := if hv : v ∉ B.vertices then key (owner v hv) else 0
  have hi (X : W) (v : V) (hv : v ∈ X.1.1) : idx v = key X := by
    have hn := (S.valid X.1 X.2).2.1 v hv
    simp only [idx, dif_pos hn]
    congr 1
    apply Subtype.ext
    by_contra he
    exact Finset.disjoint_left.mp (S.disjoint (owner v hn).2 X.2 he) (howner v hn) hv
  have hroot : idx B.root = 0 := by simp [idx, show B.root ∈ B.vertices from Or.inl rfl]
  let H0 : A → ℕ := ∑ X ∈ S.blocks, X.counts G
  have hcnt (X : W) (a : A) : X.1.counts G a ≤ H0 a := by
    simp only [H0, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun T => T.counts G a) (fun _ _ => Nat.zero_le _) X.2
  have hblock (u v : V) (h : idx u = idx v) : G.weakReach (B.arcs + H0) u v := by
    by_cases hu : u ∈ B.vertices <;> by_cases hv : v ∈ B.vertices
    · exact G.weakReach_add_left ((G.weakReach_symm (B.reaches_vertex hu)).trans (B.reaches_vertex hv))
    · have he : 0 = key (owner v hv) := by
        simp only [idx, dif_neg (not_not_intro hu), dif_pos hv] at h
        exact h
      exact (Nat.ne_of_gt (hkey _)) he.symm |>.elim
    · have he : key (owner u hu) = 0 := by
        simp only [idx, dif_pos hu, dif_neg (not_not_intro hv)] at h
        exact h
      exact (Nat.ne_of_gt (hkey _)) he |>.elim
    · have he : owner u hu = owner v hv := hinjKey (by simpa [idx, hu, hv] using h)
      exact G.weakReach_add_right (G.weakReach_mono (hcnt (owner u hu))
        ((S.valid _ (owner u hu).2).2.2.2 u (howner u hu) v (he ▸ howner v hv)))
  have hlocal (a : A) (ha : 0 < H0 a) : D.rank (G.tail a) = D.rank (G.head a) := by
    have hn := ha.ne'
    simp only [H0, Finset.sum_apply, InitializationBlock.counts] at hn
    obtain ⟨X, hX, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨P, hP, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
    exact P.2.2.2.2 a ((P.1.2.counts_pos a).mp (Nat.pos_of_ne_zero hp))
  let budget (i : ℕ) := if h : ∃ X, key X = i then r * σ (Classical.choose h) else 0
  have hbudget (X : W) : budget (key X) = r * σ X := by
    have he : ∃ Y, key Y = key X := ⟨X, rfl⟩
    simp only [budget, dif_pos he, hinjKey (Classical.choose_spec he)]
  have hbn (i : ℕ) : 0 ≤ budget i := by
    unfold budget
    split
    · exact mul_nonneg hr0 (S.nonnegative _ (Classical.choose ‹∃ X, key X = i›).2)
    · exact le_rfl
  have hbud0 : budget 0 = 0 := by
    apply dif_neg
    rintro ⟨X, hX⟩
    exact (hkey X).ne' hX
  have hmon {i j : ℕ} (hi' : 0 < i) (hij : i ≤ j) : budget j ≤ budget i := by
    by_cases hj : ∃ X, key X = j
    · obtain ⟨Y, rfl⟩ := hj
      obtain ⟨X, hX⟩ := hex i hi' (hij.trans (Nat.succ_le_of_lt (codes (value Y)).isLt))
      rw [← hX, hbudget, hbudget]
      exact mul_le_mul_of_nonneg_left (hσ X Y (hX ▸ hij)) hr0
    · simp only [budget, dif_neg hj]
      exact hbn i
  let vertexSet (P : G.Circuit) := Finset.univ.filter fun v => v ∈ P.2.vertices
  let indexSet (P : G.Circuit) := (vertexSet P).image idx
  have hindexne (P : G.Circuit) : (indexSet P).Nonempty :=
    ⟨idx P.1, Finset.mem_image.mpr ⟨P.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2.start_mem⟩, rfl⟩⟩
  let anchor (P : G.Circuit) := (indexSet P).min' (hindexne P)
  have haSpec (P : G.Circuit) :
      (∃ v ∈ P.2.vertices, idx v = anchor P) ∧ ∀ v ∈ P.2.vertices, anchor P ≤ idx v := by
    refine ⟨?_, fun v hv => Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)⟩
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hindexne P))
    exact ⟨v, (Finset.mem_filter.mp hv).2, he⟩
  let raw := G.passageCost (fun p => rawPrice (G.head p.1))
  have hraw (P : G.Circuit) : G.passageCost price P ≤ raw P :=
    List.sum_le_sum fun p _ => (hprice p).2
  let passes (P : G.Circuit) := raw P ≤ budget (anchor P) ∧
    G.passageCost price P ≤ γ / (γ - 1) * G.anchoredCost idx anchor price P
  have hpass (P : G.Circuit) (hp : G.LocalMergeCircuit B D P)
      (hcross : ∃ a ∈ P.2.arcs, ¬ G.weakReach (B.arcs + H0) (G.tail a) (G.head a)) : passes P := by
    let C : {C // G.LocalMergeCircuit B D C} := ⟨P, hp⟩
    obtain ⟨v, hv, hvidx⟩ := (haSpec P).1
    have hvB := hp.2.2.1 v hv
    let I := owner v hvB
    have hvi : v ∈ I.1.1 := howner v hvB
    have hIk : key I = anchor P := (hi I v hvi).symm.trans hvidx
    have hvert : (↑(G.circuitBlock C).1 : Set V) = P.2.vertices := G.circuitBlock_vertices C
    have hv' : v ∈ (↑(G.circuitBlock C).1 : Set V) := hvert.symm ▸ hv
    have hm : ¬ Disjoint (G.circuitBlock C).1 I.1.1 := fun h =>
      Finset.disjoint_left.mp h hv' hvi
    have hord (T : G.InitializationBlock (B := B) (D := D)) (hT : T ∈ S.blocks)
        (hTouch : ¬ Disjoint (G.circuitBlock C).1 T.1) : σ ⟨T, hT⟩ ≤ σ I := by
      obtain ⟨z, hz, hzT⟩ : ∃ z ∈ (G.circuitBlock C).1, z ∈ T.1 := by
        by_contra! h
        exact hTouch (Finset.disjoint_left.mpr h)
      exact hσ I ⟨T, hT⟩ (hIk ▸ hi ⟨T, hT⟩ z hzT ▸ (haSpec P).2 z (hvert ▸ hz))
    have hnew (T : G.InitializationBlock (B := B) (D := D)) (hT : T ∈ S.blocks) : C ∉ T.2 := by
      intro hC
      obtain ⟨a, ha, hn⟩ := hcross
      have hle : P.counts a ≤ T.counts G a := by
        simp only [InitializationBlock.counts, Finset.sum_apply]
        exact Finset.single_le_sum (f := fun Q => Q.1.counts a) (fun _ _ => Nat.zero_le _) hC
      exact hn (G.weakReach_add_right (G.weakReach_arc
        (((P.2.counts_pos a).mpr ha).trans_le (hle.trans (hcnt ⟨T, hT⟩ a)))))
    have hix (z : V) (hz : z ∈ P.2.vertices) : idx z = anchor P ↔ z ∈ I.1.1 := by
      refine ⟨fun he => ?_, fun hz' => (hi I z hz').trans hIk⟩
      have hn := hp.2.2.1 z hz
      have he' : owner z hn = I := hinjKey (by simpa only [idx, dif_pos hn, hIk] using he)
      exact he' ▸ howner z hn
    have hθraw : θ * raw P ≤ G.passageCost price P := by
      unfold raw passageCost
      rw [← List.sum_map_mul_left]
      exact List.sum_le_sum fun p _ => (hbaseline _).trans (hprice p).1
    obtain ⟨hh, ha⟩ := G.maximal_initialization_prices hγ hε.le hε' hθ hb0
      (fun p => (hprice p).1) S n hS hn0 hscale C I.1 I.2 hm hord hnew idx anchor hix (raw P) hθraw
    exact ⟨(hIk ▸ hbudget I) ▸ hh, ha⟩
  rcases G.merge_stage lp maxflow rounding B D idx hroot anchor (fun P _ => haSpec P)
      raw budget (fun {_ _} => hmon) passes (fun _ _ h => h.1) H0 hblock hlocal with
    ⟨P, hp, hno, hcross⟩ | ⟨R, hpassR⟩
  · exact (hno (hpass P hp hcross)).elim
  let init := S.blocks.toList.flatMap (fun X => X.2.toList.map Subtype.val)
  let initCost := ∑ X ∈ S.blocks, X.effectiveCost G price
  have hInitSum {M : Type} [AddCommMonoid M] (f : G.Circuit → M) :
      (init.map f).sum = ∑ X ∈ S.blocks, ∑ C ∈ X.2, f C.1 := by
    have he {T U : Type} (l : List T) (g : T → List U) (f : U → M) :
        ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih]
    unfold init
    rw [he, ← List.sum_toFinset _ (Finset.nodup_toList S.blocks), Finset.toList_toFinset]
    apply Finset.sum_congr rfl
    intro X _
    rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList X.2), Finset.toList_toFinset]
    rfl
  have hInit : (init.map Circuit.counts).sum = H0 := hInitSum _
  have hInitCost : (init.map (G.passageCost price)).sum = initCost := hInitSum _
  have hInitSpec (P : G.Circuit) (hp : P ∈ init) : G.LocalMergeCircuit B D P := by
    obtain ⟨X, -, hX⟩ := List.mem_flatMap.mp hp
    obtain ⟨C, -, rfl⟩ := List.mem_map.mp hX
    exact C.2
  let H := init ++ R.batches.flatten ++ R.searches.map Prod.snd
  refine ⟨H, R.terminalLocal, R.terminalBack, ?_, ?_, R.terminalDegree, R.terminalCost,
    R.terminalSupport, ?_⟩
  · intro P hP
    rcases List.mem_append.mp hP with hP | hP
    · rcases List.mem_append.mp hP with hP | hP
      · exact (List.mem_append.mp hP).elim (hInitSpec P)
          (fun h => R.localCircuits P (List.mem_append_left _ (List.mem_append_left _ h)))
      · exact R.localCircuits P (List.mem_append_left _ (List.mem_append_right _ hP))
    · exact R.localCircuits P (List.mem_append_right _ hP)
  · intro v
    simpa only [H, List.map_append, List.sum_append, List.map_map, Function.comp_def, hInit, add_assoc]
      using R.connected v
  · intro maxPrice hBase hPrices
    have hmax₀ (v : V) : 0 ≤ maxPrice v := (hb0 v).trans (hBase v)
    have hbound (X : W) (v : V) : X.1.price G baseline price v ≤ maxPrice v := by
      apply Finset.max'_le
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hBase v
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hP, hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨C, hC, hpc⟩ := Finset.mem_biUnion.mp hP
      have hc : C.1 ∈ init := List.mem_flatMap.mpr ⟨X.1, Finset.mem_toList.mpr X.2,
        List.mem_map.mpr ⟨C, Finset.mem_toList.mpr hC, rfl⟩⟩
      exact hv ▸ hPrices C.1 (List.mem_append_left _ (List.mem_append_left _ hc)) p (List.mem_toFinset.mp hpc)
    let keys := Finset.univ.image key
    have hk0 : 0 ∉ keys := by
      rintro h
      obtain ⟨X, -, hX⟩ := Finset.mem_image.mp h
      exact (hkey X).ne' hX
    have hset : G.componentIndices idx (B.arcs + H0) ⊆ insert 0 keys := by
      intro i h
      obtain ⟨v, hv, -⟩ := (G.componentIndices_spec idx _ i).mp h
      by_cases hn : v ∉ B.vertices
      · simp only [← hv, idx, dif_pos hn]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨owner v hn, Finset.mem_univ _, rfl⟩)
      · simp only [← hv, idx, dif_neg hn]
        exact Finset.mem_insert_self ..
    have hsum : (∑ i ∈ G.componentIndices idx (B.arcs + H0), budget i) ≤ ∑ X : W, σ X := by
      calc
        _ ≤ ∑ i ∈ insert 0 keys, budget i :=
          Finset.sum_le_sum_of_subset_of_nonneg hset (fun i _ _ => hbn i)
        _ = ∑ X : W, r * σ X := by
          rw [Finset.sum_insert hk0, hbud0, zero_add]
          unfold keys
          rw [Finset.sum_image (fun _ _ _ _ h => hinjKey h)]
          exact Finset.sum_congr rfl fun X _ => hbudget X
        _ ≤ _ := Finset.sum_le_sum fun X _ => mul_le_of_le_one_left (S.nonnegative X.1 X.2) hr
    have hblockSum : (∑ X ∈ S.blocks, ∑ v ∈ X.1, rate * X.price G baseline price v) ≤
        rate * ∑ v, maxPrice v := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ X ∈ S.blocks, ∑ v ∈ X.1, rate * maxPrice v :=
          Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hbound ⟨X, hX⟩ v) hrate
        _ = ∑ v ∈ S.blocks.biUnion Prod.fst, rate * maxPrice v := (Finset.sum_biUnion S.disjoint).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
          mul_nonneg hrate (hmax₀ v))
    have hbs : initCost + (∑ i ∈ G.componentIndices idx (B.arcs + H0), budget i) ≤
        γ / (1 - ε) * (∑ v, maxPrice v) + ε * 0 := by
      have he : initCost + (∑ X : W, σ X) = ∑ X ∈ S.blocks, ∑ v ∈ X.1, rate * X.price G baseline price v := by
        change initCost + (∑ X ∈ S.blocks.attach, σ X) = _
        rw [show (∑ X ∈ S.blocks.attach, σ X) = ∑ X ∈ S.blocks, X.slack G rate baseline price from
          Finset.sum_attach S.blocks (fun X => X.slack G rate baseline price)]
        simp [initCost, InitializationBlock.slack, Finset.sum_sub_distrib, add_sub_cancel]
      rw [mul_zero, add_zero]
      exact ((add_le_add le_rfl hsum).trans_eq he).trans hblockSum
    have hcost := R.cost_bound G hγ hε.le hθ price maxPrice hmax₀
      (fun batch hb P hP p hp => hPrices P
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨batch, hb, hP⟩))) p hp)
      hzero hbn hbs (fun P _ => hraw P) (fun batch hb P hp => (hpassR batch hb P hp).2)
      (by simpa using Finset.sum_nonneg (fun v _ => hmax₀ v))
    simpa only [H, List.map_append, List.sum_append, List.map_map, Function.comp_def, hInitCost,
      add_assoc, add_comm, add_left_comm] using hcost


end
end ATSP.Network
