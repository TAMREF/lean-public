import DirectedSteiner.SAT.Reduction

/-! Cardinality identities for the actual encoding, test, response,
and terminal types. The terminals alone dominate the replies. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


set_option synthInstance.maxSize 1024
namespace Design

variable {s U h : ℕ} (B : Design s U)

theorem copies : Fintype.card (Rep (degree s) U (bits s)) =
    8*U*degree s * bits s^2 := by
  simp only [Rep,Query,Visit,Fintype.card_prod,Fintype.card_fin]
  ring

theorem tests_size : Fintype.card B.C = order s^(vars s*U) := by
  rw [tests,B.field]

theorem response_size : Fintype.card (B.A h) = order s^(degree s*U*h) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,B.field,← pow_mul]

theorem output : Fintype.card B.W ≤ Fintype.card B.Z := by
  have hm := B.m.entry_size (J:=Index B.K (vars s) (bits s)) (fun _ => 0)
  rw [Fintype.card_fun,Fintype.card_fun]
  exact Nat.pow_le_pow_left (hm.symm.trans_le (card_le_univ _)) _

theorem answers : Fintype.card (B.A h) ≤ (Fintype.card B.W)^h := by
  rw [response_size,order,Fintype.card_fun,← pow_mul,← pow_mul,copies]
  have hle : bits s*(degree s*U*h) ≤ 8*U*degree s*bits s^2*h := by
    calc
      _ = 1 * U*degree s*bits s*h := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide))) (Nat.le_self_pow (by decide) _))
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans
    (Nat.pow_le_pow_left (Encoding.branching _) _)

theorem tests_pos : 0 < Fintype.card B.C := Fintype.card_pos

theorem alphabet_pos (hs : 0 < s) : 0 < Fintype.card B.W :=
  lt_of_lt_of_le (by decide : 0 < 2) (output_size B.N.pos B.N.samples (by
    have := bits_lower hs
    omega))

theorem tests_le (hs : 0 < s) : Fintype.card B.C ≤ Fintype.card (B.Sinks h) := by
  rw [Protocol.count_terminals]
  exact Nat.le_mul_of_pos_right _ (pow_pos (B.alphabet_pos hs) _)

theorem responses_le : Fintype.card (B.A h) ≤ Fintype.card (B.Sinks h) := by
  rw [Protocol.count_terminals]
  exact B.answers.trans (Nat.le_mul_of_pos_left _ B.tests_pos)

theorem test_lower : order s ^ vars s ≤ Fintype.card B.C := by
  rw [tests_size]
  exact Nat.pow_le_pow_right (by unfold order; positivity) (Nat.le_mul_of_pos_right _ B.N.samples)

theorem lower : 4*s ≤ Fintype.card B.C :=
  (order_lower s).trans ((Nat.le_self_pow (vars_pos s).ne' _).trans B.test_lower)

theorem table_bound : tableSize s ≤ (Fintype.card B.C)^2 := by
  have hx : bits s ≤ order s := Nat.lt_two_pow_self.le
  rw [sq]
  exact Nat.mul_le_mul ((hx.trans (Nat.le_self_pow (vars_pos s).ne' _)).trans B.test_lower) B.test_lower

end Design
end DirectedSteiner.SAT
