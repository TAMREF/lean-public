import DirectedSteiner.Clique.Blocks

/-! Markov's inequality in counting form. Any prescribed subsets
of responses with few bad blocks obey the same bound. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique.Blocks


variable {w q : ℕ} {A B : Type} [Fintype A] [Fintype B]
    {ok : Fin w → A → B → Prop} {conflict : Fin w → A → Prop}

theorem heavy {j : ℕ} (h : 16 * (q+5) * j < w) :
    two (-(w:ℝ)/16) ≤ sigma q ^ j := by
  rw [sigma,two_pow]
  apply two_mono.monotone
  have he : (16:ℝ)*((q:ℝ)+5)*j < w := by exact_mod_cast h
  linarith only [he]

theorem few [Nonempty A] (H : Conditions ok conflict) (hb : Fintype.card B = 2^q)
    (low : (Fin w → A) → Finset (Fin w → B))
    (hl : ∀ c, ∀ b ∈ low c, 16*(q+5)*mistakes ok c b < w) :
    (∑ c, ((low c).card:ℝ)) ≤ Fintype.card (Fin w → A) * two (-(w:ℝ)/8) := by
  apply le_of_mul_le_mul_right _ (two_pos (-(w:ℝ)/16))
  rw [sum_mul]
  calc
    _ ≤ ∑ c : Fin w → A, ∑ b : Fin w → B, sigma q ^ mistakes ok c b := by
      apply sum_le_sum
      intro c _
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum fun b h => heavy (hl c b h)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          pow_nonneg (sigma_pos _).le _)
    _ ≤ _ := weighted H hb
    _ ≤ _ := by
      rw [mul_assoc,← two_add]
      exact mul_le_mul_of_nonneg_left (two_mono.monotone (by linarith [Nat.cast_nonneg (α:=ℝ) w])) (by positivity)

end DirectedSteiner.Clique.Blocks
