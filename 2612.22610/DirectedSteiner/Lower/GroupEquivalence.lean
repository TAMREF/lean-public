import DirectedSteiner.Lower.GroupOrient
import DirectedSteiner.Lower.GroupForget

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Groups
open Rounding GroupSteiner

variable {V E K : Type} [Fintype V] [Fintype E] [Fintype K] [DecidableEq K]
  (I : Instance V E K)

set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

theorem group_equivalence :
    (digraph I).terminals.card = Fintype.card K ∧
    ∀ b : ℝ, (∃ S, I.feasible S ∧ (I.value S : ℝ) ≤ b) ↔
      ∃ A, (digraph I).Feasible A ∧ (prices I).bill A ≤ b := by
  refine ⟨?_,fun b => ⟨?_,?_⟩⟩
  · change ((univ : Finset K).image (Sum.inr : K → V ⊕ K)).card = _
    rw [card_image_of_injective _ Sum.inr_injective,card_univ]
  · rintro ⟨S,hS,hs⟩
    obtain ⟨A,hA,h⟩ := orient I hS
    exact ⟨A,hA.1,h.trans hs⟩
  · rintro ⟨A,hA,ha⟩
    obtain ⟨hS,h⟩ := forget_arcs I hA
    exact ⟨_,hS,h.trans ha⟩

end DirectedSteiner.Groups
