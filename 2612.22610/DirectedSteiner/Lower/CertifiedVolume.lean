import DirectedSteiner.Lower.ExactSize
import DirectedSteiner.Reopt.SAT
import DirectedSteiner.SAT.LogSize

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Design
open Reopt Reopt.Exact

variable {s U : ℕ} (B : Design s U) (F : Formula s) (h : ℕ) [NeZero h]

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 65536

private theorem end_volume {x w c a : ℕ} (hx : 2 ≤ x)
    (hw : w ≤ x) (hc : c ≤ x) (ha : a ≤ x) :
    w * (c + c * (a + 1)) ≤ x^5 := by
  have h : a + 2 ≤ x^2 := by nlinarith
  calc
    _ = w * (c * (a + 2)) := by ring
    _ ≤ x * (x * x^2) := Nat.mul_le_mul hw (Nat.mul_le_mul hc h)
    _ = x^4 := by ring
    _ ≤ x^5 := Nat.pow_le_pow_right (by omega) (by decide)

theorem certified_volume (hs : h ≤ s) (R : Reader (B.reduction F h))
    {Γ : ℕ} (hg : Γ ≤ 2^U) :
    Fintype.card ((layout R).Network Γ) ≤ extent s h U ^ 40 ∧
    Fintype.card (Ends (B.reduction F h)) ≤ 2^(5*volume s h U) ∧
    lg (Fintype.card ((layout R).Network Γ)) ≤
      1206*(s/h:ℝ) + h*U*(overhead s:ℝ) ∧
    lg (Fintype.card (Ends (B.reduction F h))) ≤ h*U*(overhead s:ℝ) := by
  have hh := NeZero.pos h
  have sp := hh.trans_le hs
  have he := B.lower_extent sp hh
  have hn : 4 ≤ extent s h U := by omega
  have huv : U ≤ volume s h U := by
    have hw := width_large sp
    exact (Nat.le_mul_of_pos_left U hh).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < width s) 7))
  have hx : 2 ≤ 2^volume s h U := Nat.le_self_pow (B.N.samples.trans_le huv).ne' _
  have hx' : 2^volume s h U ≤ extent s h U :=
    Nat.pow_le_pow_right (by decide) (by omega : volume s h U ≤ 2*volume s h U+3*blocks s h)
  have hw : Fintype.card B.W ^ h ≤ 2^volume s h U :=
    (Nat.pow_le_pow_left B.output h).trans (B.states sp)
  have ha : Fintype.card (B.A h) ≤ 2^volume s h U := B.answers.trans hw
  have hc := B.test_bound sp hh
  have hg' := (hg.trans (Nat.pow_le_pow_right (by decide) huv)).trans hx'
  let _ : Nonempty B.W := Fintype.card_pos_iff.mp (B.alphabet_pos sp)
  let _ : Nonempty B.Z := Fintype.card_pos_iff.mp ((B.alphabet_pos sp).trans_le B.output)
  obtain ⟨_,ht,hnet⟩ := exact_size R hn hh (by omega)
    (hw.trans hx') (B.bounded_states sp) (hc.trans hx') (ha.trans hx')
    (fun i => (F.choices i).trans (raw_choices s h U)) hg'
  have hend : Fintype.card (Ends (B.reduction F h)) ≤ 2^(5*volume s h U) := by
    rw [mul_comm 5,pow_mul]
    exact ht.trans (end_volume hx hw hc ha)
  refine ⟨hnet,hend,?_,?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card ((layout R).Network Γ)) with hz|hp
    · rw [hz,Nat.cast_zero,lg,Real.logb_zero]
      positivity
    exact log_work hp hh hs (hnet.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  · rcases Nat.eq_zero_or_pos (Fintype.card (Ends (B.reduction F h))) with hz|hp
    · rw [hz,Nat.cast_zero,lg,Real.logb_zero]
      positivity
    apply (log_nat hp hend).trans
    exact_mod_cast (Nat.mul_le_mul_right (volume s h U) (show 5 ≤ 402 by decide)).trans
      (pay_volume sp)

end DirectedSteiner.SAT.Design
