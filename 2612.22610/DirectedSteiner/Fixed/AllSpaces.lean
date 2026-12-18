import DirectedSteiner.Fixed.Bottom
import DirectedSteiner.Fixed.Successor
import DirectedSteiner.Fixed.Distance
import DirectedSteiner.Fixed.Split

/-! Spaces at all levels over a fixed square field. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem all_spaces {K : Type} [Field K] [Fintype K] {q : ℕ}
    (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    Nonempty (Tower K q) := by
  have levels (d : ℕ) : Split.HasLevel K q d (Split.genusAt q d) := by
    induction d with
    | zero => exact Split.bottom_level hq hK
    | succ d ih => exact Split.successor_level hq hK ih
  refine ⟨{ order := hK
            genus := fun e => Split.genusAt q (e-1)
            bound := ?_
            split := ?_ }⟩
  · intro e he
    have hb := Split.genus_bound hq (e-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ e by omega)] at hb
  · intro e he m hm
    apply Classical.choice
    obtain ⟨A,_,_,_,⟨L⟩⟩ := levels (e-1)
    exact L.spaces hq hK (by rwa [Nat.sub_add_cancel (show 1 ≤ e by omega)])

end DirectedSteiner.Fixed
