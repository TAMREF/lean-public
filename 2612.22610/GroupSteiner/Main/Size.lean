import GroupSteiner.Main.Ratio

/-! Bit bounds in terms of the explicitly listed input. The size below
counts each item once and each price bit once. Index bits and incidences
may increase the input length, so it suffices to bound work in this size. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Instance

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] (I : Instance V E G)

def bits (e : E) := digits (I.cost e).num.natAbs + digits (I.cost e).den
def size := 2 + Fintype.card V + Fintype.card E + Fintype.card G + ∑ e, I.bits e

theorem size_parts :
    2 ≤ I.size ∧ Fintype.card V+1 ≤ I.size ∧ Fintype.card E+1 ≤ I.size ∧
      Fintype.card G+1 ≤ I.size ∧ ∑ e, I.bits e ≤ I.size := by
  unfold size
  omega

theorem bit_bound (e : E) : I.bits e ≤ I.size :=
  (single_le_sum (f:=I.bits) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans I.size_parts.2.2.2.2

theorem denom_bound : I.denom ≤ 2^I.size := by
  calc
    _ ≤ ∏ e, 2^I.bits e := by
      apply prod_le_prod
      intro e _
      apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (I.cost e).den).le.trans
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    _ = 2^(∑ e, I.bits e) := prod_pow_eq_pow_sum ..
    _ ≤ _ := Nat.pow_le_pow_right (by decide) I.size_parts.2.2.2.2

theorem edge_bound (e : E) : I.integral.price e ≤ 2^(2*I.size) := by
  have h : (I.cost e).num.natAbs ≤ 2^I.size :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans (I.bit_bound e)))
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul h ((Nat.div_le_self _ _).trans I.denom_bound)

theorem total_bound : I.integral.bill univ ≤ 2^(3*I.size) := by
  have he : Fintype.card E ≤ 2^I.size :=
    ((Nat.le_succ _).trans I.size_parts.2.2.1).trans Nat.lt_two_pow_self.le
  calc
    _ ≤ ∑ _e : E, 2^(2*I.size) := sum_le_sum (fun e _ => I.edge_bound e)
    _ = Fintype.card E * 2^(2*I.size) := by simp
    _ ≤ 2^I.size * 2^(2*I.size) := Nat.mul_le_mul_right _ he
    _ = _ := by rw [← pow_add,show I.size+2*I.size = 3*I.size by omega]

theorem level_count : I.integral.levels.card ≤ 3*I.size+1 :=
  I.integral.levels_bound.trans (Nat.succ_le_succ (Nat.clog_le_of_le_pow I.total_bound))

theorem level_price {j : ℕ} (hj : j ∈ I.integral.levels) : I.integral.budget j ≤ 2^(3*I.size+2) := by
  apply (I.integral.budget_bound j hj).trans
  rw [pow_add]
  have := I.total_bound
  have hp := Nat.lt_two_pow_self (n:=3*I.size)
  omega

theorem matrix_bound (l : List V) (hl : l.length ≤ Fintype.card V) (u v : V)
    {p : Network.Entry E} (hp : p ∈ I.integral.floyd l u v) : p.1 ≤ 2^(4*I.size) := by
  apply (I.integral.floyd_value l u v p hp).trans
  apply (Nat.mul_le_mul_left _ I.total_bound).trans
  rw [← pow_add]
  have := I.size_parts.2.1
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem call_count : I.integral.rounds ≤ roundsConstant * I.size * I.size :=
  I.integral.rounds_le.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((digits_le _).trans I.size_parts.2.1))
    ((digits_le _).trans I.size_parts.2.2.2.1))

end GroupSteiner.Instance
