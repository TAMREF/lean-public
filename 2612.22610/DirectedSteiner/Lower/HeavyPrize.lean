import DirectedSteiner.Lower.PrizeScaling

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

set_option linter.unusedSectionVars false in
theorem heavy_prize {S : Finset V} (hne : S.Nonempty) {p : V → ℝ} (hp : ∀ t ∈ S, 0 ≤ p t)
    (f : V → ℕ)
    {N : ℕ} (hf : ∀ t ∈ S, f t < N) :
    ∃ i < N, let U := S.filter fun t => f t = i
             U.Nonempty ∧ gain p S ≤ N * gain p U := by
  let bins := S.image f
  let score := fun i => gain p (S.filter fun t => f t = i)
  obtain ⟨i,hi,hm⟩ := exists_max_image bins score (hne.image f)
  obtain ⟨x,hx,he⟩ := mem_image.mp hi
  have sub : bins ⊆ range N := by
    intro k hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hf y hy)
  have hcard : bins.card ≤ N := (card_le_card sub).trans_eq (card_range N)
  have hn : 0 ≤ score i := sum_nonneg fun t ht => hp t (mem_filter.mp ht).1
  refine ⟨i,mem_range.mp (sub hi),⟨x,mem_filter.mpr ⟨hx,he⟩⟩,?_⟩
  calc
    gain p S = ∑ k ∈ bins, score k :=
      (sum_fiberwise_of_maps_to (g:=f) (fun _ h => mem_image_of_mem f h) p).symm
    _ ≤ bins.card • score i := sum_le_card_nsmul bins score (score i) hm
    _ ≤ (N:ℝ)*score i := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hn

end DirectedSteiner.Rounding.Prize
