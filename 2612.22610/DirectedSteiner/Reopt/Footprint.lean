import DirectedSteiner.Reopt.Reduction

/-! A polynomial bound for the explicit graph including all positions on the splitting and merging paths. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt


def expandedSize (Γ d w q : ℕ) :=
  ((d+1)*(2*w+2+(Γ*(w*(2*w+2)+1)+1)*q)+1) * (3*w+w)

theorem expandedSize_mono {Γ d w q Γ' d' w' q' : ℕ} (hg : Γ ≤ Γ') (hd : d ≤ d')
    (hw : w ≤ w') (hq : q ≤ q') :
    expandedSize Γ d w q ≤ expandedSize Γ' d' w' q' := by
  unfold expandedSize
  gcongr

namespace Frame
variable {X Y A T B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype T] [Fintype B]

def footprint (_R : Frame X Y A T B) :=
  Fintype.card X + Fintype.card Y + Fintype.card A + Fintype.card T + Fintype.card B + 1

theorem size (R : Frame X Y A T B) (Γ q : ℕ) (hq : ∀ i, R.toll i ≤ q) :
    Fintype.card (R.Network Γ) ≤ expandedSize Γ R.depth R.footprint q := by
  have he : Fintype.card (Point X Y T) ≤ R.footprint := by
    simp only [footprint,Point,Fintype.card_sum,Fintype.card_option]
    omega
  have ha : Fintype.card (Move X A T B) ≤ R.footprint := by
    simp only [footprint,Move,Fintype.card_sum]
    omega
  have ht := Plan.Ordered.time_le R.plan (R.plan.multiplier Γ) q R.plan.height hq
  unfold Network
  rw [Plan.Ordered.vertices]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 1))
  unfold expandedSize Plan.multiplier Plan.allowance Plan.width Plan.slack
  change ((R.depth+1)*_+1)*_ ≤ _
  gcongr

end Frame
end DirectedSteiner.Reopt
