import ATSP.MergeStage

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

noncomputable section

/-- The effective price of a stored route uses its actual ordered ports. -/
def effectivePassagePrice (θ : ℝ) (boundary diameter : V → ℝ)
    (augmented : A × A → ℝ) (p : A × A) : ℝ :=
  boundary (G.head p.1) + max (θ * diameter (G.head p.1)) (augmented p)

def passageCost (price : A × A → ℝ) (C : G.Circuit) : ℝ :=
  (C.passages.map price).sum

def anchoredCost (idx : V → ℕ) (anchor : G.Circuit → ℕ)
    (price : A × A → ℝ) (C : G.Circuit) : ℝ :=
  G.passageCost (fun p => if idx (G.head p.1) = anchor C then price p else 0) C

private def batchCharge (idx : V → ℕ) (anchor : G.Circuit → ℕ)
    (price : A × A → ℝ) (batch : List G.Circuit) (v : V) : ℝ :=
  (batch.map fun C => G.passageCost
    (fun p => if anchor C = idx v ∧ G.head p.1 = v then price p else 0) C).sum

omit [Fintype A] in
private theorem passage_sum_over_vertices (f : A × A → ℝ) (l : List (A × A)) :
    (l.map f).sum = ∑ v : V, (l.map (fun p => if G.head p.1 = v then f p else 0)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih]
    simp

omit [Fintype A] in
private theorem anchoredCost_split (idx : V → ℕ) (anchor : G.Circuit → ℕ)
    (price : A × A → ℝ) (batch : List G.Circuit) :
    (batch.map (G.anchoredCost idx anchor price)).sum =
      ∑ v : V, G.batchCharge idx anchor price batch v := by
  induction batch with
  | nil => simp [batchCharge]
  | cons C batch ih =>
    simp only [List.map_cons, List.sum_cons, ih, batchCharge, Finset.sum_add_distrib]
    congr 1
    rw [anchoredCost, passageCost, G.passage_sum_over_vertices]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    apply List.map_congr_left
    intro p _
    by_cases hv : G.head p.1 = v
    · subst v
      by_cases ha : anchor C = idx (G.head p.1)
      · simp [ha]
      · simp [ha, Ne.symm ha]
    · simp [hv]

omit [Fintype V] [Fintype A] in
private theorem batchCharge_zero (idx : V → ℕ) (anchor : G.Circuit → ℕ)
    (price : A × A → ℝ) (batch : List G.Circuit) (v : V)
    (h : ∀ C ∈ batch, anchor C ≠ idx v) :
    G.batchCharge idx anchor price batch v = 0 := by
  unfold batchCharge
  rw [List.map_congr_left (g := fun _ => 0) (fun C hC => by
    simp [passageCost, h C hC])]
  simp

omit [Fintype V] in
private theorem batchCharge_degree (idx : V → ℕ) (anchor : G.Circuit → ℕ)
    (price : A × A → ℝ) (batch : List G.Circuit) (v : V) {b : ℝ}
    (hb : 0 ≤ b) (hprice : ∀ C ∈ batch, ∀ p ∈ C.passages, G.head p.1 = v → price p ≤ b) :
    G.batchCharge idx anchor price batch v ≤ (↑(G.indegree (batch.map Circuit.counts).sum v : ℕ) : ℝ) * b := by
  induction batch with
  | nil => simp [batchCharge, indegree]
  | cons C batch ih =>
    have hC : G.passageCost (fun p => if anchor C = idx v ∧ G.head p.1 = v then price p else 0) C ≤
        (↑(G.indegree C.counts v : ℕ) : ℝ) * b := by
      have he : (↑(G.indegree C.counts v : ℕ) : ℝ) * b =
          (C.passages.map (fun p => if G.head p.1 = v then b else 0)).sum := by
        rw [← C.passage_indegree v]
        generalize C.passages = l
        induction l with
        | nil => simp
        | cons p l ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, ih]
          by_cases h : G.head p.1 = v <;> simp [h]
      rw [he]
      unfold passageCost
      apply List.sum_le_sum
      intro p hp
      by_cases h : G.head p.1 = v
      · by_cases hj : anchor C = idx v
        · simpa [h, hj] using hprice C List.mem_cons_self p hp h
        · simp [h, hj, hb]
      · simp [h]
    have hs : G.indegree (List.map Circuit.counts (C :: batch)).sum v =
        G.indegree C.counts v + G.indegree (batch.map Circuit.counts).sum v := by
      unfold indegree
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split <;> rfl
    rw [hs, Nat.cast_add, add_mul]
    exact add_le_add hC (ih (fun P hp => hprice P (List.mem_cons_of_mem _ hp)))

/-- Charge the retained cover passages at their actual anchor vertices.
An anchor occurs in only one retained batch, so its cost is bounded by
twice the largest retained price at the vertex. -/
theorem retained_cover_charges {B : G.Backbone} {D : G.MergeCoverInput B}
    {idx : V → ℕ} {anchor : G.Circuit → ℕ} {raw : G.Circuit → ℝ}
    {budget : ℕ → ℝ} {H : A → ℕ} (R : G.FinishedMerge B D idx anchor raw budget H)
    (price : A × A → ℝ) (maxPrice : V → ℝ)
    (hmax : ∀ v, 0 ≤ maxPrice v)
    (hprice : ∀ batch ∈ R.batches, ∀ C ∈ batch, ∀ p ∈ C.passages, price p ≤ maxPrice (G.head p.1))
    (hzero : ∀ p, G.head p.1 ∉ D.designated → price p ≤ 0) :
    (R.batches.flatten.map (G.anchoredCost idx anchor price)).sum ≤
      2 * ∑ v, maxPrice v := by
  have hsplit (l : List (List G.Circuit)) :
      (l.flatten.map (G.anchoredCost idx anchor price)).sum =
        ∑ v : V, (l.map (fun batch => G.batchCharge idx anchor price batch v)).sum := by
    induction l with
    | nil => simp
    | cons batch l ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        Finset.sum_add_distrib]
      rw [G.anchoredCost_split idx anchor price batch, ih]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  let b := G.batchCharge idx anchor price
  have hBound (batch : List G.Circuit) (hb : batch ∈ R.batches) : b batch v ≤ 2 * maxPrice v := by
    by_cases hv : v ∈ D.designated
    · have hdegree : (↑(G.indegree (batch.map Circuit.counts).sum v : ℕ) : ℝ) ≤ 2 := by
        exact_mod_cast R.batchDegree batch hb v hv
      exact (G.batchCharge_degree idx anchor price batch v (hmax v) (fun C hC p hp he =>
        he ▸ hprice batch hb C hC p hp)).trans (mul_le_mul_of_nonneg_right hdegree (hmax v))
    · have hz := G.batchCharge_degree idx anchor price batch v (b := 0) le_rfl
        (fun C hC p hp he => hzero p (he ▸ hv))
      rw [mul_zero] at hz
      exact hz.trans (mul_nonneg (by norm_num) (hmax v))
  have hsum (l : List (List G.Circuit))
      (hl : ∀ batch ∈ l, batch ∈ R.batches)
      (hp : l.Pairwise (fun l r => ∀ P ∈ l, ∀ Q ∈ r, anchor P ≠ anchor Q)) :
      (l.map (fun batch => b batch v)).sum ≤ 2 * maxPrice v := by
    induction l with
    | nil => simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hmax v)
    | cons batch l ih =>
      obtain ⟨hsep, hsep'⟩ := List.pairwise_cons.mp hp
      by_cases h : ∃ C ∈ batch, anchor C = idx v
      · obtain ⟨C, hC, he⟩ := h
        have hzero' (B' : List G.Circuit) (hB' : B' ∈ l) : b B' v = 0 :=
          G.batchCharge_zero idx anchor price B' v
            (fun Q hQ he' => hsep B' hB' C hC Q hQ (he.trans he'.symm))
        have hs : (l.map (fun batch => b batch v)).sum = 0 := by
          rw [List.map_congr_left (g := fun _ => 0) hzero']
          simp
        simpa only [List.map_cons, List.sum_cons, hs, add_zero] using hBound batch (hl _ List.mem_cons_self)
      · push Not at h
        have hz : b batch v = 0 := G.batchCharge_zero idx anchor price batch v h
        simpa only [List.map_cons, List.sum_cons, hz, zero_add] using
          ih (fun B' hB' => hl _ (List.mem_cons_of_mem _ hB')) hsep'
  exact hsum R.batches (fun _ h => h) R.batchAnchors

/-- Sum the actual circuits kept by a finished stage. The two successful
restart tests are excluded through their raw and anchor bounds; the initial
partition budget pays for its circuits and the distinct search charges. -/
theorem FinishedMerge.cost_bound {B : G.Backbone} {D : G.MergeCoverInput B}
    {idx : V → ℕ} {anchor : G.Circuit → ℕ} {raw : G.Circuit → ℝ}
    {budget : ℕ → ℝ} {H : A → ℕ}
    (R : G.FinishedMerge B D idx anchor raw budget H)
    {γ ε θ initCost rawTotal : ℝ}
    (hγ : 1 < γ) (hε : 0 ≤ ε) (hθ : 0 < θ)
    (price : A × A → ℝ) (maxPrice : V → ℝ)
    (hmax : ∀ v, 0 ≤ maxPrice v)
    (hprice : ∀ batch ∈ R.batches, ∀ C ∈ batch, ∀ p ∈ C.passages, price p ≤ maxPrice (G.head p.1))
    (hzero : ∀ p, G.head p.1 ∉ D.designated → price p ≤ 0)
    (hbudgetNonneg : ∀ i, 0 ≤ budget i)
    (hbudget : initCost + (∑ i ∈ G.componentIndices idx (B.arcs + H), budget i) ≤
      γ / (1 - ε) * (∑ v, maxPrice v) + ε * rawTotal)
    (hraw : ∀ C, G.LocalMergeCircuit B D C → G.passageCost price C ≤ raw C)
    (hanchor : ∀ batch ∈ R.batches, ∀ C ∈ batch, G.passageCost price C ≤
      γ / (γ - 1) * G.anchoredCost idx anchor price C)
    (hbase : θ * rawTotal ≤ ∑ v, maxPrice v) :
    initCost + ((R.searches.map (fun p => G.passageCost price p.2)).sum +
      (R.batches.flatten.map (G.passageCost price)).sum) ≤
        mergingCoefficient γ ε θ * ∑ v, maxPrice v := by
  have hSearch : (R.searches.map (fun p => G.passageCost price p.2)).sum ≤
      ∑ i ∈ G.componentIndices idx (B.arcs + H), budget i := by
    calc
      _ ≤ (R.searches.map (fun p => budget p.1)).sum := by
        apply List.sum_le_sum
        intro p hp
        have hmem : p.2 ∈ R.batches.flatten ++ R.searches.map Prod.snd ++ R.terminalLocal :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
        exact (hraw p.2 (R.localCircuits p.2 hmem)).trans (R.searchSpec p hp).2
      _ = ∑ i ∈ (R.searches.map Prod.fst).toFinset, budget i := by
        rw [List.sum_toFinset _ R.searchCharges]
        simp only [List.map_map, Function.comp_def]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
          exact (R.searchSpec p hp).1
        · exact fun i _ _ => hbudgetNonneg i
  have hCover : (R.batches.flatten.map (G.passageCost price)).sum ≤
      γ / (γ - 1) * (2 * ∑ v, maxPrice v) := by
    have hscale : 0 ≤ γ / (γ - 1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ (R.batches.flatten.map (fun C => γ / (γ - 1) * G.anchoredCost idx anchor price C)).sum := by
        apply List.sum_le_sum
        intro C hC
        obtain ⟨batch, hb, hC⟩ := List.mem_flatten.mp hC
        exact hanchor batch hb C hC
      _ = γ / (γ - 1) * (R.batches.flatten.map (G.anchoredCost idx anchor price)).sum :=
        List.sum_map_mul_left ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (G.retained_cover_charges R price maxPrice hmax hprice hzero) hscale
  have hr : rawTotal ≤ (∑ v, maxPrice v) / θ :=
    (le_div_iff₀ hθ).mpr (by simpa [mul_comm] using hbase)
  have hm := mul_le_mul_of_nonneg_left hr hε
  unfold mergingCoefficient
  have he : (γ / (1 - ε) + 2 * γ / (γ - 1) + ε / θ) * (∑ v, maxPrice v) =
      γ / (1 - ε) * (∑ v, maxPrice v) +
        γ / (γ - 1) * (2 * ∑ v, maxPrice v) +
        ε * ((∑ v, maxPrice v) / θ) := by ring
  rw [he]
  linarith


end
end ATSP.Network
