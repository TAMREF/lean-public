import GroupSteiner.CompressedTour.Layout

/-! A discrete certificate that enough calls remain. With f calls per
halving, j whole blocks and t further calls suffice if
f times the population is strictly below (f+t) times 2^j. -/

namespace GroupSteiner.Greedy

def Enough (f n a : ℕ) :=
  ∃ j t : ℕ, f*j+t ≤ n ∧ f*a < (f+t) * 2^j

variable {f n a b : ℕ}

theorem start (hf : 0 < f) {k : ℕ} (h : a ≤ k) :
    Enough f (f*(Nat.log 2 k + 1)) a := by
  refine ⟨Nat.log 2 k+1,0,le_rfl,?_⟩
  rw [Nat.add_zero]
  exact Nat.mul_lt_mul_of_pos_left (h.trans_lt (Nat.lt_pow_succ_log_self (by decide) k)) hf

theorem finish (hf : 0 < f) (h : Enough f 0 a) : a = 0 := by
  obtain ⟨j,t,he,hl⟩ := h
  have hz : j = 0 := by
    by_contra! hj
    have := Nat.mul_pos hf (Nat.pos_of_ne_zero hj)
    omega
  have ht : t = 0 := by omega
  rw [hz,ht,pow_zero,mul_one,add_zero] at hl
  by_contra! ha
  exact hl.not_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha))

theorem consume (hf : 0 < f) (ha : 0 < a) (h : Enough f (n+1) a)
    (hb : b ≤ a) (step : f*b + a ≤ f*a) : Enough f n b := by
  have partialBlock (j t : ℕ) (he : f*j+(t+1) ≤ n+1)
      (hl : f*a < (f+(t+1))*2^j) : Enough f n b := by
    refine ⟨j,t,by omega,?_⟩
    have ht : b*(f+(t+1)) ≤ a*(f+t) := by
      linarith only [step,hb,Nat.mul_le_mul_left t hb]
    apply Nat.lt_of_mul_lt_mul_left (a:=f+(t+1))
    have hm := Nat.mul_lt_mul_of_pos_left hl (show 0 < f+t by omega)
    linarith only [Nat.mul_le_mul_left f ht,hm]
  obtain ⟨j,t,he,hl⟩ := h
  cases t with
  | succ t => exact partialBlock _ _ he hl
  | zero =>
    cases j with
    | zero =>
      simp only [Nat.add_zero,pow_zero,mul_one] at hl
      exact (hl.not_ge (Nat.le_mul_of_pos_right _ ha)).elim
    | succ j =>
      apply partialBlock j (f-1)
      · rw [Nat.mul_succ] at he
        omega
      · rw [Nat.sub_add_cancel hf]
        rw [add_zero,pow_succ] at hl
        linarith only [hl]

end GroupSteiner.Greedy
