import DirectedSteiner.Lower.OddBudget
import DirectedSteiner.Lower.FinalRest

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

abbrev Vec (n p : ℕ) := Low n (cutoff n) → ZMod p

theorem wire_card {A : Type} [Fintype A] [Fact p.Prime] (hp : p ≤ 2^(10*n))
    (ha : Fintype.card A ≤ 2^(bitBudget n (rounds n))) :
    Fintype.card (Fin 2 → Entry A (Vec n p) p) ≤ 2^(wireBits n) := by
  let D := 10*n*(1+(n+1)^cutoff n)
  have hp' : p ≤ 2^D := hp.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (by positivity)))
  have hv : p^(Fintype.card (Low n (cutoff n))) ≤ 2^D := by
    apply (Nat.pow_le_pow_left hp _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ ((final_card n).trans (Nat.le_add_left ..)))
  have he : Fintype.card (Entry A (Vec n p) p) ≤
      2^(bitBudget n (rounds n) + 2 + D) := by
    unfold Entry Vec
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [add_assoc,pow_add]
    apply Nat.mul_le_mul ha
    rw [pow_add]
    omega
  rw [Fintype.card_fun,Fintype.card_fin,wireBits,mul_comm 2 _,pow_mul]
  exact Nat.pow_le_pow_left he _

theorem output_card {A : Type} [Fintype A] [Fact p.Prime] :
    Fintype.card (Fin 2 → Output A) ≤ Fintype.card (Fin 2 → Entry A (Vec n p) p) := by
  rw [Fintype.card_fun,Fintype.card_fun]
  apply Nat.pow_le_pow_left
  unfold Output Entry
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,ZMod.card]
  apply Nat.mul_le_mul_left
  have hp := (Fact.out : p.Prime).two_le
  have hv : 0 < Fintype.card (Vec n p) := Fintype.card_pos
  omega

end DirectedSteiner.Fixed.Odd.Construction
