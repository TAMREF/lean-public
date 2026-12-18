import DirectedSteiner.Lower.PriceChoices
import DirectedSteiner.Lower.FiniteAssembly

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP
open Filter Tradeoff.Target
variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def Improves (G : Net V) (j Γ : ℕ) :=
  ∃ ρ : ℝ, ρ < Γ ∧
  Represents G (sequenceSpace G j (batches G.terminals.card))
    (fun x => (∃ hj : 0 < j, ∃ C, Uniform G hj x C) ∧ RoundsTo G ρ x)

private theorem improves_at {j Γ : ℕ} (hj : 0 < j) (hk : 2 ≤ G.terminals.card)
    (h : guaranteeAt G.terminals.card j < Γ) : Improves G j Γ := by
  refine ⟨_,h,(uniform_lp hk hj).imp le_rfl ?_⟩
  exact fun _ h => ⟨⟨hj,h.1⟩,h.2⟩

theorem improve_both {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ j l : ℕ,
      1 ≤ j ∧ (j:ℝ) ≤ C * (lg n)^(1-γ) ∧ 1 ≤ l ∧
      (l:ℝ) ≤ C * lg n / lg (lg n) ∧
      ∀ (V : Type) [Fintype V] (G : Net V), Fintype.card V ≤ n →
        2 ≤ G.terminals.card →
        Improves G j (powerPrice γ n) ∧ Improves G l (fourthPrice n) := by
  obtain ⟨C,hC,h⟩ := price_choices hg hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨j,l,hj,hj',hl,hl',hp,hf⟩ := hn
  refine ⟨j,l,hj,hj',hl,hl',?_⟩
  intro X _ G hx hk
  have hn' := (card_le_univ G.terminals).trans hx
  exact ⟨improves_at hj hk (hp _ hn'),improves_at hl hk (hf _ hn')⟩

end DirectedSteiner.Rounding.FiniteLP
