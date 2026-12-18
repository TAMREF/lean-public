import DirectedSteiner.Weights.Mass

/-! Assign each step to one maximizing label. Reindexing the charges proves the subgradient inequality and equality at the current allocation. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Market
variable {V : Type} [Fintype V] (M : Market V)

def fee (i : ℕ) (p : List V) :=
  Allocation.price M.j M.q i * Allocation.delta M.G M.c p

def mark (z : Shares V) (t : V) (i : ℕ) (p : List V) :=
  if M.winner z p = t then M.fee i p else 0

def norm := (M.j:ℝ)*M.P

def loss (z : Shares V) (t : V) (o : List V) :=
  (∑ i ∈ range M.j, M.mark z t i (ancestor (i+1) o)) / M.norm

def income (z y : Shares V) :=
  ∑ t ∈ M.G.terminals, ∑ o ∈ M.leaves t, y t o * M.loss z t o

def value (z : Shares V) := (M.allocation z).phi M.G M.c M.j M.q

structure Limits : Prop where
  depth : 0 < M.j
  positive : 0 < M.P
  low : 0 ≤ M.q
  high : M.q ≤ 1

variable {M}

omit [Fintype V] in
theorem Limits.pos (h : M.Limits) : 0 < M.norm :=
  mul_pos (Nat.cast_pos.mpr h.depth) h.positive

omit [Fintype V] in
theorem Limits.fee_nn (h : M.Limits) (i : ℕ) (p : List V) : 0 ≤ M.fee i p := by
  apply mul_nonneg _ (M.G.distance_pos M.c _ _)
  unfold Allocation.price
  split
  · exact h.low
  · exact zero_le_one

theorem Limits.loss_bound (h : M.Limits) (z : Shares V) {t : V} {o : List V}
    (ho : o ∈ M.leaves t) : 0 ≤ M.loss z t o ∧ M.loss z t o ≤ 1 := by
  constructor
  · apply div_nonneg _ h.pos.le
    apply sum_nonneg
    intro i _
    unfold mark
    split
    · exact h.fee_nn .. 
    · exact le_rfl
  · rw [loss,div_le_iff₀ h.pos,one_mul]
    apply le_trans _ (show (∑ _i ∈ range M.j, M.P) = M.norm by
      rw [sum_const,card_range,nsmul_eq_mul,norm]).le
    apply sum_le_sum
    intro i hi
    unfold mark
    split
    · have ht := (M.mem.mp ho).2.2.2 i (mem_range.mp hi)
      refine le_trans (mul_le_of_le_one_left (M.G.distance_pos M.c _ _) ?_) ht.2
      unfold Allocation.price
      split
      · exact h.high
      · exact le_rfl
    · exact h.positive.le

variable (M)

theorem distribute (y : Shares V) (t : V) {i : ℕ} (hi : i ≤ M.j) (f : List V → ℝ) :
    ∑ p ∈ words V i, M.mass y p t * f p =
      ∑ o ∈ M.leaves t, y t o * f (ancestor i o) := by
  simp only [mass,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro o ho
  have hl := ancestor_length (hi.trans_eq (M.mem.mp ho).1.symm)
  have he : ancestor i o ∈ words V i := in_words.mpr hl
  rw [sum_eq_single_of_mem _ he]
  · rw [hl,ite_eq_left rfl]
  · intro p hp hne
    rw [in_words.mp hp,ite_eq_right (Ne.symm hne),zero_mul]

theorem winner_sum (z y : Shares V) (i : ℕ) (p : List V) :
    ∑ t ∈ M.G.terminals, M.mass y p t * M.mark z t i p =
      M.mass y p (M.winner z p) * M.fee i p := by
  by_cases ht : M.winner z p ∈ M.G.terminals
  · simp [mark,mul_ite,ht]
  · rw [M.absent _ _ _ ht,zero_mul]
    apply sum_eq_zero
    intro t ht'
    rw [mark,ite_eq_right (show M.winner z p ≠ t from fun e => ht (e.symm ▸ ht')),mul_zero]

theorem charges (h : M.Limits) (z y : Shares V) :
    M.norm * M.income z y = ∑ i ∈ range M.j, ∑ p ∈ words V (i+1),
      M.mass y p (M.winner z p) * M.fee i p := by
  have hl (t : V) (o : List V) : M.norm * (y t o * M.loss z t o) =
      ∑ i ∈ range M.j, y t o * M.mark z t i (ancestor (i+1) o) := by
    rw [loss,mul_left_comm,mul_div_cancel₀ _ h.pos.ne',mul_sum]
  unfold income
  simp only [mul_sum,hl]
  have he (t : V) : (∑ o ∈ M.leaves t, ∑ i ∈ range M.j,
      y t o * M.mark z t i (ancestor (i+1) o)) =
      ∑ i ∈ range M.j, ∑ p ∈ words V (i+1), M.mass y p t * M.mark z t i p := by
    rw [sum_comm]
    exact sum_congr rfl (fun i hi => (M.distribute y t (mem_range.mp hi) (M.mark z t i)).symm)
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl (fun p _ => M.winner_sum z y i p)

theorem expand (z : Shares V) : M.value z = ∑ i ∈ range M.j, ∑ p ∈ words V (i+1),
    (M.allocation z).cap p * M.fee i p := by
  simp only [value,Allocation.phi,Allocation.layer,mul_sum,fee]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm ..))

theorem exact_loss (h : M.Limits) (z : Shares V) :
    M.norm * M.income z z = M.value z := (M.charges h z z).trans (M.expand z).symm

theorem compare (h : M.Limits) (z y : Shares V) :
    M.norm * M.income z y ≤ M.value y := by
  rw [M.charges h,M.expand]
  exact sum_le_sum (fun i _ => sum_le_sum (fun p _ =>
    mul_le_mul_of_nonneg_right (M.max_mass y p _) (h.fee_nn i p)))

end Market
end DirectedSteiner.Rounding
