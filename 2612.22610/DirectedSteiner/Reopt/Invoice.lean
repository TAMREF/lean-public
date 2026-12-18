import DirectedSteiner.Reopt.Savings

/-! Sum the prices of marked transitions using an injective list of names. A second inequality permits overcounting the omitted transitions. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt


namespace Plan
variable {X A T I : Type} (P : Plan X A T) {D : Finset A}

variable [Fintype A] in
theorem omitted_spec {e : A} : e ∈ P.omitted D ↔ e ∈ P.supplied ∧ e ∉ D := mem_sdiff

theorem lower_list (s : Finset I) (g : I → A) (hi : Function.Injective g)
    (hs : ∀ i ∈ s, g i ∈ D) : ∑ i ∈ s, P.cost (g i) ≤ P.bill D := by
  have hsub : s.image g ⊆ D := image_subset_iff.mpr hs
  rw [bill,← sum_image hi.injOn]
  exact sum_le_sum_of_subset hsub

theorem upper_list (s : Finset I) (g : I → A) (hi : Function.Injective g)
    (hs : ∀ e ∈ D, P.cost e ≠ 0 → ∃ i ∈ s, g i = e) :
    P.bill D ≤ ∑ i ∈ s, P.cost (g i) := by
  have hsub : D.filter (fun e => P.cost e ≠ 0) ⊆ s.image g :=
    fun e he => mem_image.mpr (hs e (mem_filter.mp he).1 (mem_filter.mp he).2)
  unfold bill
  rw [← sum_image hi.injOn,← sum_filter_ne_zero]
  exact sum_le_sum_of_subset hsub

end Plan
end DirectedSteiner.Reopt
