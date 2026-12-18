import DirectedSteiner.Tradeoff.Algorithm
import DirectedSteiner.CurveSat
import DirectedSteiner.Tradeoff.Scale

/-! Construct a trial and check the returned subgraph. A tape can only
be accepted by exhibiting a verified assignment. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open SAT
set_option synthInstance.maxSize 8192

namespace Pair
variable {s : ℕ} (t : Pair s) (F : Formula s) {B : Bounds} (A : Algorithm B)

include t in
theorem input : 0 < s := t.positive.trans_le t.size

def data := design t.input t.samples t.fits
abbrev instanceGraph := (t.data.reduction F t.h).unitGraph
abbrev vertexCount := Fintype.card (t.data.Nodes₁ F t.h)
abbrev sinkCount := Fintype.card (t.data.Sinks t.h)
abbrev work := t.data.work F t.h

theorem admissible : UnitInstance (t.instanceGraph F) :=
  ⟨Ports.degree _,Ports.unit_cost _,(t.data.reduction F t.h).unit_feasible,
    (t.data.laws F t.h t.input).terminals⟩

def perform (cut : Option ℕ) : Decision :=
  let R := A.operate (t.instanceGraph F) (t.admissible F)
  R.inspect (fun X => (t.data.extract F t.h X).Nonempty) (t.work F) cut

theorem deterministic (ha : A.Deterministic) (cut : Option ℕ) :
    (t.perform F A cut).Deterministic := ha _ _

theorem sound (cut : Option ℕ) : (t.perform F A cut).Sound F :=
  Run.sound _ (fun _ => t.data.certified F t.h)

theorem correct {cut : Option ℕ}
    (hg : lg (3*((t.h:ℝ)+1)) + B.lam (t.vertexCount F) t.sinkCount < t.u)
    (ht : ∀ r, cut = some r → two (B.tau (t.vertexCount F) t.sinkCount) ≤ r) :
    (t.perform F A cut).Correct F := by
  refine Run.correct (A.operate (t.instanceGraph F) (t.admissible F))
    (test:=fun X => (t.data.extract F t.h X).Nonempty) (work:=t.work F) (cut:=cut)
    (fun _ => t.data.certified F t.h) ?_ ht
  intro X hx
  exact (t.data.gap F t.h t.input (B.ratio_pos ..).le (B.ratio_gap hg) hx).mpr

theorem sizes : 4*s ≤ t.vertexCount F ∧ 0 < t.sinkCount ∧ t.sinkCount ≤ t.vertexCount F ∧
    lg t.sinkCount ≤ t.termExponent ∧ lg (t.vertexCount F) ≤ t.timeExponent ∧
    lg (t.work F) ≤ t.timeExponent := by
  have hp := t.data.ports F t.h
  have hs := t.data.satbounds F t.h t.size
  exact ⟨(t.data.input_bound F t.h t.input).trans hp,(t.admissible F).terminal,
    (t.data.terminals F t.h).trans hp,hs.1,(max_le_iff.mp hs.2).1,(max_le_iff.mp hs.2).2⟩

theorem vertices : 0 < t.vertexCount F :=
  (t.sizes F).2.1.trans_le (t.sizes F).2.2.1

theorem limited {r : ℕ} (w : (t.perform F A (some r)).Tape) :
    (t.perform F A (some r)).steps w ≤ t.work F + (t.vertexCount F)^6 + r :=
  Run.limited (A.operate (t.instanceGraph F) (t.admissible F)) (test:=fun X =>
    (t.data.extract F t.h X).Nonempty) (work:=t.work F) w

theorem full (w : (t.perform F A none).Tape) :
    ((t.perform F A none).steps w:ℝ) ≤
      t.work F + (t.vertexCount F:ℝ)^6 + two (B.tau (t.vertexCount F) t.sinkCount) :=
  Run.full (A.operate (t.instanceGraph F) (t.admissible F)) (test:=fun X =>
    (t.data.extract F t.h X).Nonempty) (work:=t.work F) w

end Pair
end DirectedSteiner.Tradeoff
