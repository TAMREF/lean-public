import DirectedSteiner.SAT.Gap
import DirectedSteiner.Lower.DecisionSearch
import DirectedSteiner.Lower.BlockClique
import DirectedSteiner.Lower.CliqueScale

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {s U : ℕ} (B : Design s U) (h : ℕ) [NeZero h] (ρ : ℝ)

def cheap (F : Formula s) :=
  let P := B.reduction F h
  ∃ X, P.unitGraph.Valid X ∧ P.unitGraph.Spans X ∧ X.card ≤ P.budget

def costly (F : Formula s) :=
  let P := B.reduction F h
  ∀ X, P.unitGraph.Valid X → P.unitGraph.Spans X → ρ*P.budget < (X.card:ℝ)

theorem padded_cliques : ∀ᶠ s : ℕ in atTop, ∀ F : Formula s,
    let L := paddedLength s
    let q := cliqueOrder L
    2 ≤ q ∧ q * 2^(3*blocks s q) ≤ 2^L ∧
      ∃ G : Clique.Graph (2^L), G.Has q ↔ F.Sat := by
  filter_upwards [padded_fit] with s hs F
  let L := paddedLength s
  let q := cliqueOrder L
  have hq : 2 ≤ q := hs.1
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨_,G,_,he⟩ := block_clique F hq hs.2.2
  exact ⟨hq,hs.2.2,G,he⟩

theorem strict_promise (hs : 0 < s) (hρ : 0 ≤ ρ) (hg : 3*((h:ℝ)+1)*ρ < 2^U)
    (F : Formula s) : (F.Sat → cheap B h F) ∧ (¬ F.Sat → costly B h ρ F) := by
  constructor
  · intro hf
    obtain ⟨X,hx,hspan,hsize⟩ := B.complete F h hs hf
    exact ⟨X,hx.1,hspan,hsize⟩
  · intro hf X hx hspan
    have hm := B.laws F h hs
    let _ : Nonempty (B.Sinks h) := Fintype.card_pos_iff.mp hm.terminals
    have hbound := B.sound F h hs hf hx
    rw [Design.price] at hbound
    dsimp only at hbound
    rw [Layered.full _ hspan] at hbound
    exact lt_of_lt_of_le
      (full_ratio (Protocol.budget_pos hm) B.loss_bound.1 B.loss_bound.2 hρ hg) hbound

theorem verified_oracle {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hs : 0 < s) (hρ : 0 ≤ ρ) (hg : 3*((h:ℝ)+1)*ρ < 2^U)
    (D : Formula s → Ω → Bool)
    (yes : ∀ F, cheap B h F → Tradeoff.Often fun r => D F r = true)
    (no : ∀ F, costly B h ρ F → Tradeoff.Often fun r => D F r = false)
    (F : Formula s) :
    (∀ w a, witness D F w = some a → F.Satisfies a) ∧
    (F.Sat → 3*Fintype.card (Coins s Ω) ≤
      4*(univ.filter fun w => (witness D F w).isSome).card) := by
  refine decision_search D F hs ?_
  intro R
  obtain ⟨hy,hn⟩ := strict_promise B h ρ hs hρ hg R
  by_cases he : R.Sat
  · simpa [he] using yes R (hy he)
  · simpa [he] using no R (hn he)

end DirectedSteiner.SAT.Decide
