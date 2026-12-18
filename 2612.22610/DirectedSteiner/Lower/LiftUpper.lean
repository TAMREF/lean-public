import DirectedSteiner.Lower.PathCostBridge
import DirectedSteiner.Lower.AllocationRound
import DirectedSteiner.Lower.Evaluation

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 16000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

theorem round_lifted (ht : 0 < Fintype.card T) (hh : 0 < G.height) (hs : G.Spans G.arcs)
    {y : Moments X T} (h : ∀ t, Lifted G t (mixed y t)) (c : Rounding.Cost X) :
    G.Valid (recover G (allocation G y) c) ∧ G.Spans (recover G (allocation G y) c) ∧
    c.bill (recover G (allocation G y) c) ≤ layerRatio G * bill G y c.val := by
  obtain ⟨ha,_,hc⟩ := path_allocation ht hh h
  obtain ⟨hw,_⟩ := dual_charge ht hh h
  obtain ⟨hv,hs',hb⟩ := path_round hh hs ha hw c
  exact ⟨hv,hs',hb.trans (mul_le_mul_of_nonneg_left (path_budget ht h _ ha hc c)
    (by unfold layerRatio; positivity))⟩

theorem levels_suffice (ht : 0 < Fintype.card T) (hh : 0 < G.height) (hs : G.Spans G.arcs)
    {d : ℕ} (hd : G.height + 1 ≤ d) (M : ℕ) :
    gap G (SA G d) M (layerRatio G) ∧ gap G (SOS G d) M (layerRatio G) := by
  have bound (P : Moments X T → Prop) (hp : ∀ y, P y → SA G d y ∨ SOS G d y) :
      gap G P M (layerRatio G) := by
    intro w hw y hy q hq
    let c : Rounding.Cost X := ⟨w,by
      intro e
      obtain ⟨j,_,he⟩ := hw e
      rw [he]
      positivity⟩
    obtain ⟨hv,hspan,hb⟩ := round_lifted ht hh hs (lifted_moments hd (hp y hy) hh) c
    exact (hq _ hv hspan).trans hb
  exact ⟨bound _ (fun _ h => Or.inl h),bound _ (fun _ h => Or.inr h)⟩

end DirectedSteiner.Lower.Flow
