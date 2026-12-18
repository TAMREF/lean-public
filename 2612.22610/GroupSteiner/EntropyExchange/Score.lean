import GroupSteiner.EntropyExchange.Words

/-! Exact objective for a deterministic exchange. Each record contributes one
factor equal to its own prefix multiplicity. Grouping these factors gives
the product of n^n in the paper. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
variable {ι α : Type*} {t : ℕ} [Fintype ι]

def multiplicityProduct (X : ι → α) : ℕ :=
  ∏ i, (fiber X (X i)).card

theorem multiplicity_grouped (X : ι → α) :
    multiplicityProduct X = ∏ a ∈ values X, (fiber X a).card ^ (fiber X a).card := by
  have h := prod_fiberwise_of_maps_to' (s := univ) (g:=X)
    (fun i _ => in_values X i) (fun a => (fiber X a).card)
  simpa only [multiplicityProduct, prod_const, fiber] using h.symm

def numerator (V : ι → Word α t) : ℕ :=
  ∏ j ∈ range t, multiplicityProduct (prefixes V (j+1))

def totalCost (W V : ι → Word α t) : ℕ := ∑ i, changeCost (W i) (V i)

def denominator (W V : ι → Word α t) : ℕ := 2 ^ totalCost W V

theorem multiplicity_pos (X : ι → α) : 0 < multiplicityProduct X :=
  prod_pos (fun i _ => fiber_pos (in_values X i))

theorem numerator_pos (V : ι → Word α t) : 0 < numerator V :=
  prod_pos (fun _ _ => multiplicity_pos _)

theorem denominator_pos (W V : ι → Word α t) : 0 < denominator W V :=
  pow_pos (by decide) _

theorem totalCost_bound (W V : ι → Word α t) :
    totalCost W V ≤ t * Fintype.card ι := by
  have h := sum_le_sum (s:=(univ : Finset ι)) (f:=fun i => changeCost (W i) (V i))
    (g:= fun _ => t) (fun i _ => Nat.sub_le _ _)
  simpa [totalCost,mul_comm] using h

theorem numerator_bound (V : ι → Word α t) :
    numerator V ≤ Fintype.card ι ^ (t * Fintype.card ι) := by
  rw [Nat.mul_comm, pow_mul]
  have h' (X : ι → List α) : multiplicityProduct X ≤ Fintype.card ι ^ Fintype.card ι := by
    simpa only [multiplicityProduct, prod_const, card_univ] using
      (prod_le_prod (s:=univ) (fun i _ => card_le_univ (fiber X (X i))))
  simpa only [numerator, prod_const, card_range] using
    prod_le_prod (s:=range t) (fun j _ => h' (prefixes V (j+1)))

/-- A comparison of two objective values needs integers with at most
1 + tm(1 + ceil(log₂ m)) binary digits. -/
theorem score_bit_bound (W V U : ι → Word α t) :
    numerator V * denominator W U ≤
      2 ^ (t * Fintype.card ι * (Nat.clog 2 (Fintype.card ι) + 1)) := by
  rw [mul_add, mul_one, pow_add, mul_comm (t * Fintype.card ι) (Nat.clog ..), pow_mul]
  apply Nat.mul_le_mul
  · exact (numerator_bound V).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  · exact Nat.pow_le_pow_right (by decide) (totalCost_bound W U)

theorem lg_nat_prod {κ : Type*} (s : Finset κ) (f : κ → ℕ) (h : ∀ i ∈ s, 0 < f i) :
    lg (↑(∏ i ∈ s, f i) : ℝ) = ∑ i ∈ s, lg (f i) := by
  rw [Nat.cast_prod]
  exact Real.logb_prod _ _ (fun i hi => (show 0 < (f i:ℝ) by exact_mod_cast h i hi).ne')

variable [Nonempty ι]

theorem entropy_product (X : ι → α) :
    lg (multiplicityProduct X) =
      Fintype.card ι * lg (Fintype.card ι) - Fintype.card ι * entropy X := by
  rw [multiplicityProduct, lg_nat_prod _ _ (fun i _ => fiber_pos (in_values X i)),
    entropy_counts, sub_sub_cancel,
    sum_counts (in_values X) (fun a => lg (fiber X a).card)]

theorem potential_product (V : ι → Word α t) :
    lg (numerator V) =
      t * (Fintype.card ι * lg (Fintype.card ι)) - Fintype.card ι * potential V := by
  rw [numerator,lg_nat_prod _ _ (fun _ _ => multiplicity_pos _)]
  simp only [entropy_product, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    potential, mul_sum]

theorem cost_product (W V : ι → Word α t) :
    lg (denominator W V) = Fintype.card ι * meanCost W V := by
  rw [denominator,Nat.cast_pow,Nat.cast_ofNat,lg_pow_two,meanCost,avg_rows,
    mul_div_cancel₀ _ (pop_pos ι).ne',totalCost,Nat.cast_sum]

/-- An exact integer comparator for the objective. -/
theorem compare_exact (W V U : ι → Word α t) :
    numerator U * denominator W V ≤ numerator V * denominator W U ↔
    potential V + meanCost W V ≤ potential U + meanCost W U := by
  have hv : 0 < (numerator V:ℝ) := by exact_mod_cast numerator_pos V
  have hu : 0 < (numerator U:ℝ) := by exact_mod_cast numerator_pos U
  have hdv : 0 < (denominator W V:ℝ) := by exact_mod_cast denominator_pos W V
  have hdu : 0 < (denominator W U:ℝ) := by exact_mod_cast denominator_pos W U
  have hlog := Real.logb_le_logb two_gt_one (mul_pos hu hdv) (mul_pos hv hdu)
  have hcast : numerator U * denominator W V ≤ numerator V * denominator W U ↔
      (numerator U:ℝ) * denominator W V ≤ (numerator V:ℝ) * denominator W U := by norm_cast
  rw [hcast,← hlog]
  change lg _ ≤ lg _ ↔ _
  rw [lg_mul hu.ne' hdv.ne',lg_mul hv.ne' hdu.ne',potential_product,potential_product,
    cost_product,cost_product]
  constructor
  · intro h
    apply (mul_le_mul_iff_right₀ (pop_pos ι)).mp
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_left h (pop_pos ι).le]

end GroupSteiner
