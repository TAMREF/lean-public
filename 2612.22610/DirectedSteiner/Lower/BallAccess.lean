import DirectedSteiner.Lower.PrizeBall

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768


set_option linter.unusedSectionVars false in
theorem inside_mono {A : Arcs V} (ha : A ⊆ G.arcs) {v : V} (hv : Reach G.root A v)
    {B : ℝ} (hc : c.bill A ≤ B) : inside G c B v := by
  exact ⟨hv.mono ha,(G.distance_bound c G.root v ha hv).trans hc⟩

theorem ball_access {A : Arcs V} (ha : A ⊆ G.arcs) {v : V} (hv : Reach G.root A v)
    {B : ℝ} (hc : c.bill A ≤ B) : Reach G.root (A ∩ (ball G c B G.root).arcs) v := by
  induction hv with
  | root => exact .root
  | step h e ih =>
    exact .step ih (mem_inter.mpr ⟨e,mem_filter.mpr
      ⟨ha e,inside_mono ha (.step h e) hc⟩⟩)

set_option linter.unusedSectionVars false in
theorem ball_closed {v w : V} {B : ℝ} (hv : inside G c B v)
    (hw : Reach v (ball G c B v).arcs w) : inside G c B w := by
  cases hw with
  | root => exact hv
  | step _ he => exact (mem_filter.mp he).2

end DirectedSteiner.Rounding.Prize
