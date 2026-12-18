import DirectedSteiner.Lower.PathSpace
import DirectedSteiner.Lower.IntegralPoint
import DirectedSteiner.Lower.Evaluation
import DirectedSteiner.Lower.PathCostBridge

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

theorem tree_paths (ht : 0 < Fintype.card T) (hh : 0 < G.height)
    (A : Arcs X) (ha : G.Tree A) (hs : G.Spans A) :
    ∃ a : Allocation X, a.Rules (net G) G.height ∧ supported G a ∧
      ∀ e ∈ G.arcs, pathCharge G a e ≤ incidence A e := by
  obtain ⟨b,hb,he⟩ := integral_point G A ha hs
  have h := lifted_moments (G:=G) le_rfl
    (Or.inl (evaluation hb (G.height+1)).1) hh
  obtain ⟨hw,hc⟩ := dual_charge ht hh h
  refine ⟨_,(path_allocation ht hh h).1,hw,fun e hen => (hc e hen).trans ?_⟩
  simp [Eval,point,he e,incidence]

end DirectedSteiner.Lower.Flow
