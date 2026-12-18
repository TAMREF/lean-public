import GroupSteiner.EntropyExchange.Ticks

/-!
# Exchanging histories (Sections 6.1 and 7)

The proof is independent of the graph and metric. The rows of the input can
be indexed by any finite nonempty linear order. The main statements below
specialize to a list of m words. The finite probability space is used only
in the proof of the scan; neither choice in the loop evaluates a logarithm.

* Draw, Bucket and Move implement the common threshold and donor rank.
* Gain proves the binary information bound; Pay sums it over prefixes.
* Tail and Stop bound conditional entropy by summing over dyadic blocks.
* Score, Select and Loop give the integer comparisons and deterministic run.
* Ticks proves the amortized bound for a stream of letters.
-/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

/-- Testing only observed positive rates below one is sufficient. -/
theorem Block.Fires.observed {ι α : Type*} [Fintype ι] {t : ℕ} {b : Block ι α t}
    {δ : ℝ} (h : b.Fires δ) : ∃ j : ι, b.Fires (b.rate (b.Z j)) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (b.selected δ) (fun i => b.rate (b.Z i)) h.nonempty
  have hr := (b.mem_selected.mp hj).2
  have he : b.selected (b.rate (b.Z j)) = b.selected δ := by
    ext i
    constructor
    · intro hi
      obtain ⟨hy,hp,hle⟩ := b.mem_selected.mp hi
      exact b.mem_selected.mpr ⟨hy,hp,hle.trans hr.2⟩
    · intro hi
      obtain ⟨hy,hp,_⟩ := b.mem_selected.mp hi
      exact b.mem_selected.mpr ⟨hy,hp,hm i hi⟩
  have hb : b.beta (b.rate (b.Z j)) = b.beta δ := by rw [Block.beta,he]; rfl
  exact ⟨j,hr.1,hr.2.trans_lt h.lt,by rw [hb]; linarith [h.trigger,hr.2]⟩

variable {m t : ℕ} {α : Type*}

/-- The exchange lemma. The trace certifies the actual sequence of
deterministically chosen operations, including every replacement cost. -/
theorem exchanging_histories (hm : 0 < m) (ht : 0 < t) (W : Fin m → Fin t → α) :
    letI : NeZero m := ⟨hm.ne'⟩
    let r := exchange ht W
    ExchangeTrace ht W r ∧ r.steps ≤ m ∧ Copy ht W r.words ∧
      (∀ i, changeCost (W i) (r.words i) ≤ r.paid i) ∧
      potential r.words + (rows (Fin m)).avg (fun i => (r.paid i:ℝ)) ≤ potential W ∧
      condEntropy r.words (bucketOf ht W) ≤ 10 * (1 + lg t) := by
  let : NeZero m := ⟨hm.ne'⟩
  have h := exchange_trace ht W
  exact ⟨h,by simpa using h.length_bound,h.spec.2.1,h.spec.2.2.1,h.spec.2.2.2.2,h.entropy⟩

/-- Polynomial bounds on scans per pass and integer sizes. The inner scan
checks one seed and the ordered list of cut pairs. Each multiplicity product
has exactly tm factors taken from [1,m]. -/
theorem exchange_scan_bounds (hm : 0 < m) (ht : 0 < t) (W : Fin m → Fin t → α) :
    letI : NeZero m := ⟨hm.ne'⟩
    (exchange ht W).steps ≤ m ∧ (tests (Fin m) t).length ≤ t*m^2 ∧
    (outcomes m).length ≤ (m+1)^4 ∧
    ∀ V U : Fin m → Fin t → α, numerator V * denominator W U ≤
      2 ^ (t*m*(Nat.clog 2 m + 1)) ∧
      (numerator U * denominator W V ≤ numerator V * denominator W U ↔
      potential V + meanCost W V ≤ potential U + meanCost W U) := by
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨(exchanging_histories hm ht W).2.1,?_,outcomes_bound m,?_⟩
  · simpa using tests_bound (Fin m) t
  · intro V U
    exact ⟨by simpa using score_bit_bound W V U, compare_exact W V U⟩

end GroupSteiner
