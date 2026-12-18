import DirectedSteiner.Lower.StageSpaces
import DirectedSteiner.Lower.PadBits

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def bitBudget (n r : ℕ) := n * (1+10*n^2)^r

theorem grow_seed {L A : Type} [Fintype L] [Fintype A] [Fact p.Prime]
    {r : ℕ} (hp : p ≤ 2^(10*n))
    (hl : Fintype.card L ≤ bitBudget n r) (ha : Fintype.card A ≤ 2^(bitBudget n r)) :
    Fintype.card (Next n L) ≤ bitBudget n (r+1) ∧
    Fintype.card (A × Fresh n p L) ≤ 2^(bitBudget n (r+1)) := by
  have hstep : bitBudget n (r+1) = bitBudget n r * (1+10*n^2) := by
    rw [bitBudget,bitBudget,pow_succ,mul_assoc]
  constructor
  · unfold Next
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hstep]
    calc
      _ = Fintype.card L * (1+10*n^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  · unfold Fresh
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    have h : p^(Fintype.card L) ≤ (2^(10*n))^(bitBudget n r) :=
      (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by positivity) hl)
    apply (Nat.mul_le_mul ha (Nat.pow_le_pow_left h n)).trans_eq
    rw [← pow_mul,← pow_mul,← pow_add,hstep]
    congr 1
    ring

end DirectedSteiner.Fixed.Odd.Construction
