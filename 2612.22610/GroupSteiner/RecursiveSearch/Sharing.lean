import GroupSteiner.RecursiveSearch.Rounding

/-! Request sets contain one copy of each query. Merging identical queries
even from different words can only decrease the weight. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {E G ι α : Type*} [Fintype ι] [Nonempty ι]

def weight (S : Finset (Request E G)) := ∑ r ∈ S, kraft r.len

theorem weight_union (S R : Finset (Request E G)) :
    weight (S ∪ R) ≤ weight S + weight R := by
  unfold weight
  have he : (∑ r ∈ S ∪ R, kraft r.len) + (∑ r ∈ S ∩ R, kraft r.len) =
      (∑ r ∈ S, kraft r.len) + ∑ r ∈ R, kraft r.len := sum_union_inter
  have hp : 0 ≤ ∑ r ∈ S ∩ R, kraft r.len := sum_nonneg fun r _ => (kraft_pos _).le
  linarith

def batch (q : ι → Option (Request E G)) : Finset (Request E G) :=
  (values q).biUnion Option.toFinset

omit [Nonempty ι] in
@[simp] theorem mem_batch {q : ι → Option (Request E G)} {r : Request E G} :
    r ∈ batch q ↔ ∃ i, q i = some r := by
  simp [batch]

theorem batch_weight (q : ι → Option (Request E G)) (W : ι → α)
    (hc : ∀ i j, W i = W j → q i = q j)
    (hd : ∀ i r, q i = some r → r.len = codeLen W i) :
    weight (batch q) ≤ (rows ι).avg (fun i => if (q i).isSome then 1 else 0) := by
  let f : Option (Request E G) → ℝ := fun r => if r.isSome then 1 else 0
  have hs : (batch q).image some ⊆ values q := by
    intro u hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact mem_values.mpr (mem_batch.mp hr)
  change _ ≤ (rows ι).avg (fun i => f (q i))
  rw [← sum_freq (in_values q)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun r _ _ => mul_nonneg (freq_nonneg q r) (by unfold f; split <;> norm_num)))
  rw [sum_image (fun _ _ _ _ h => Option.some.inj h)]
  apply sum_le_sum
  intro r hr
  obtain ⟨i,hi⟩ := mem_batch.mp hr
  have hm : fiber W (W i) ⊆ fiber q (some r) :=
    fun j hj => mem_fiber.mpr ((hc j i (mem_fiber.mp hj)).trans hi)
  rw [hd i r hi,show f (some r) = 1 by rfl,mul_one]
  apply (codeLen_weight W i).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hm) (pop_pos ι).le

theorem union_weight {β : Type*} (s : Finset β) (f : β → Finset (Request E G)) :
    weight (s.biUnion f) ≤ ∑ i ∈ s, weight (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert b s hb ih =>
    rw [biUnion_insert,sum_insert hb]
    exact (weight_union _ _).trans (add_le_add_right ih _)

end GroupSteiner.Search
