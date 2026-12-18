import GroupSteiner.EntropyExchange.Law

/-! Shannon entropy on a uniform set of records. We use the image as the support,
so no finiteness assumption about the ambient alphabet is needed. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
variable {ι α γ : Type*} [Fintype ι]

def values (X : ι → α) : Finset α := univ.image X

def fiber (X : ι → α) (a : α) : Finset ι := univ.filter (fun i => X i = a)

@[simp] theorem mem_values {X : ι → α} {a : α} :
    a ∈ values X ↔ ∃ i, X i = a := by simp [values]

@[simp] theorem mem_fiber {X : ι → α} {a : α} {i : ι} :
    i ∈ fiber X a ↔ X i = a := by simp [fiber]

theorem in_values (X : ι → α) (i : ι) : X i ∈ values X :=
  mem_values.mpr ⟨i,rfl⟩

theorem values_card (X : ι → α) : (values X).card ≤ Fintype.card ι :=
  card_image_le.trans_eq card_univ

theorem fiber_pos {X : ι → α} {a : α} (h : a ∈ values X) : 0 < (fiber X a).card := by
  obtain ⟨i,hi⟩ := mem_values.mp h
  exact card_pos.mpr ⟨i,mem_fiber.mpr hi⟩

theorem fiber_pos_at (X : ι → α) (i : ι) : 0 < ((fiber X (X i)).card : ℝ) :=
  by exact_mod_cast fiber_pos (in_values X i)

theorem sum_fibers (X : ι → α) (f : ι → ℝ) :
    ∑ a ∈ values X, ∑ i ∈ fiber X a, f i = ∑ i, f i :=
  sum_fiberwise_of_maps_to (fun i _ => in_values X i) f

theorem sum_counts {X : ι → α} {s : Finset α} (hs : ∀ i, X i ∈ s) (f : α → ℝ) :
    ∑ a ∈ s, (fiber X a).card * f a = ∑ i, f (X i) := by
  have h := sum_fiberwise_of_maps_to' (s := univ) (g:=X) (fun i _ => hs i) f
  simpa only [sum_const, nsmul_eq_mul, fiber] using h

variable [Nonempty ι]

def freq (X : ι → α) (a : α) : ℝ := (fiber X a).card / (Fintype.card ι : ℝ)

theorem freq_pos {X : ι → α} {a : α} (h : a ∈ values X) : 0 < freq X a :=
  div_pos (by exact_mod_cast fiber_pos h) (pop_pos ι)

theorem freq_pos_at (X : ι → α) (i : ι) : 0 < freq X (X i) :=
  freq_pos (in_values X i)

theorem freq_nonneg (X : ι → α) (a : α) : 0 ≤ freq X a := by
  unfold freq
  positivity

theorem freq_le_one (X : ι → α) (a : α) : freq X a ≤ 1 := by
  rw [freq, div_le_iff₀ (pop_pos ι), one_mul]
  exact_mod_cast card_le_univ _

theorem freq_prob (X : ι → α) (a : α) :
    freq X a = (rows ι).prob (fun i => X i = a) := (prob_rows _).symm

theorem sum_freq {X : ι → α} {s : Finset α} (hs : ∀ i, X i ∈ s) (f : α → ℝ) :
    ∑ a ∈ s, freq X a * f a = (rows ι).avg (fun i => f (X i)) := by
  simp only [freq, div_mul_eq_mul_div, ← sum_div, avg_rows, sum_counts hs]

theorem sum_freq_one {X : ι → α} {s : Finset α} (hs : ∀ i, X i ∈ s) :
    ∑ a ∈ s, freq X a = 1 := by
  simpa using sum_freq hs (fun _ => 1)

def entropy (X : ι → α) : ℝ :=
  (rows ι).avg (fun i => -lg (freq X (X i)))

theorem entropy_nonneg (X : ι → α) : 0 ≤ entropy X := by
  apply Law.avg_nonneg
  intro i _
  exact neg_nonneg.mpr ((lg_mono (freq_pos_at X i) (freq_le_one X _)).trans_eq lg_one)

theorem entropy_congr {X : ι → α} {Y : ι → γ}
    (h : ∀ i j, X i = X j ↔ Y i = Y j) : entropy X = entropy Y := by
  unfold entropy
  apply Law.congr
  intro i _
  have he : fiber X (X i) = fiber Y (Y i) := by ext j; simp only [mem_fiber, h]
  rw [freq, freq, he]

theorem entropy_const (a : α) : entropy (fun _ : ι => a) = 0 := by
  have he : fiber (fun _ : ι => a) a = univ := by ext; simp
  simp [entropy, freq, he]

theorem entropy_as_sum {X : ι → α} {s : Finset α} (hs : ∀ i, X i ∈ s) :
    entropy X = -∑ a ∈ s, freq X a * lg (freq X a) := by
  rw [← sum_neg_distrib]
  simpa only [mul_neg, entropy] using (sum_freq hs (fun a => -lg (freq X a))).symm

theorem entropy_counts (X : ι → α) :
    (Fintype.card ι : ℝ) * entropy X =
      Fintype.card ι * lg (Fintype.card ι) -
        ∑ a ∈ values X, (fiber X a).card * lg (fiber X a).card := by
  rw [entropy, avg_rows, mul_div_cancel₀ _ (pop_pos ι).ne',
    sum_counts (in_values X) (fun a => lg (fiber X a).card)]
  have h : ∀ i, -lg (freq X (X i)) = lg (Fintype.card ι) - lg (fiber X (X i)).card := by
    intro i
    rw [freq, lg_div (fiber_pos_at X i).ne' (pop_pos ι).ne', neg_sub]
  simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

/-- The cross-entropy bound with a possibly unnormalized reference measure.
Mass outside the image of X is allowed. -/
theorem entropy_bound {X : ι → α} {s : Finset α} (hs : ∀ i, X i ∈ s)
    (q : α → ℝ) (hq : ∀ a ∈ s, 0 < q a) :
    entropy X ≤ (rows ι).avg (fun i => -lg (q (X i))) +
      ((∑ a ∈ s, q a) - 1) * lg (Real.exp 1) := by
  have h := sum_le_sum (s:=s) (f := fun a => (freq X a - q a) * lg (Real.exp 1))
    (g := fun a => freq X a * lg (freq X a) - freq X a * lg (q a)) (by
      intro a ha
      have hg := gibbs (freq_nonneg X a) (hq a ha)
      by_cases h : freq X a = 0
      · simpa only [h, zero_mul, sub_zero] using hg
      · rw [lg_div h (hq a ha).ne', mul_sub] at hg
        exact hg)
  rw [← sum_mul, sum_sub_distrib, sum_freq_one hs, sum_sub_distrib] at h
  rw [entropy_as_sum hs, ← sum_freq hs (fun a => -lg (q a))]
  simp only [mul_neg, sum_neg_distrib]
  linarith

theorem entropy_card_le {X : ι → α} {M : ℕ} (h : (values X).card ≤ M) :
    entropy X ≤ lg M := by
  let i := Classical.arbitrary ι
  have hp : 0 < (M:ℝ) := by exact_mod_cast (card_pos.mpr ⟨X i, in_values X i⟩).trans_le h
  have hq : 0 < 1 / (M:ℝ) := by positivity
  have he := entropy_bound (in_values X) (fun _ => 1 / (M:ℝ)) (fun _ _ => hq)
  rw [Law.const, lg_div one_ne_zero hp.ne', lg_one, zero_sub, neg_neg, sum_const,
    nsmul_eq_mul, mul_one_div] at he
  exact he.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast h))) lg_e_pos.le))

/-- Chain rule convention: H(Y | X) = H(X,Y) - H(X). -/
def condEntropy (Y : ι → γ) (X : ι → α) : ℝ :=
  entropy (fun i => (X i, Y i)) - entropy X

theorem cond_entropy_ratio (Y : ι → γ) (X : ι → α) :
    condEntropy Y X = (rows ι).avg (fun i =>
      lg ((fiber X (X i)).card / ((fiber (fun j => (X j,Y j)) (X i,Y i)).card : ℝ))) := by
  rw [condEntropy, entropy, entropy, ← Law.sub]
  apply Law.congr
  intro i _
  have h1 := fiber_pos_at X i
  have h2 := fiber_pos_at (fun j => (X j,Y j)) i
  simp only [freq]
  rw [lg_div h2.ne' (pop_pos ι).ne', lg_div h1.ne' (pop_pos ι).ne',
    lg_div h1.ne' h2.ne']
  ring

theorem entropy_pair_le (X : ι → α) (Y : ι → γ) :
    entropy (fun i => (X i,Y i)) ≤ entropy X + entropy Y := by
  have hs : ∀ i, (X i,Y i) ∈ values X ×ˢ values Y :=
    fun i => mem_product.mpr ⟨in_values X i, in_values Y i⟩
  have hp := entropy_bound (X:=fun i => (X i,Y i)) hs
    (fun z => freq X z.1 * freq Y z.2)
    (fun _ h => mul_pos (freq_pos (mem_product.mp h).1) (freq_pos (mem_product.mp h).2))
  simp only [sum_product, ← mul_sum, sum_freq_one (in_values Y), mul_one,
    sum_freq_one (in_values X), sub_self, zero_mul, add_zero] at hp
  refine hp.trans_eq ?_
  rw [entropy, entropy, ← Law.add]
  apply Law.congr
  intro i _
  rw [lg_mul (freq_pos_at X i).ne' (freq_pos_at Y i).ne', neg_add]

end GroupSteiner
