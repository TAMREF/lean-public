import DirectedSteiner.Clique.Matrix

/-! Greedy binary names. Minimize the total weight of close matches
to the words already chosen. Clearing fourth powers avoids fractional
exponents in the Hamming bound. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique.Names


abbrev Name (I : Type) := I → Bit

variable {I : Type} [Fintype I] [DecidableEq I]

def distance (x y : Name I) := (univ.filter fun i => x i ≠ y i).card

def weight (x y : Name I) := ∏ i, if x i = y i then 3 else 1

omit [DecidableEq I] in
theorem symmetric (x y : Name I) : distance x y = distance y x := by
  unfold distance
  congr 1
  ext i
  simp only [mem_filter,ne_comm]

omit [DecidableEq I] in
theorem close {x y : Name I} (h : 4*distance x y < Fintype.card I) :
    3^(3*Fintype.card I) ≤ weight x y ^ 4 := by
  have hc := card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
  rw [card_univ] at hc
  have he : (univ.filter fun i => ¬ x i = y i) = (univ.filter fun i => x i ≠ y i) := by
    ext i; simp
  rw [he] at hc
  rw [weight,prod_ite,prod_const,prod_const,one_pow,mul_one,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold distance at h
  omega

theorem weights (x : Name I) : ∑ y, weight x y = 4^Fintype.card I := by
  have he (b : Bit) : ∑ a : Bit, (if b = a then 3 else 1 : ℕ) = 4 := by
    have hb (a : Bit) : (if b = a then 3 else 1 : ℕ) = 1 + if b = a then 2 else 0 := by
      split <;> decide
    simp only [hb,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,sum_ite_eq,
      mem_univ,ite_true]
  unfold weight
  rw [← Fintype.prod_sum (fun i (b : Bit) => if x i = b then (3:ℕ) else 1)]
  simp only [he,prod_const,card_univ]

def load {k : ℕ} (words : Fin k → Name I) (y : Name I) := ∑ i, weight (words i) y

def best {k : ℕ} (words : Fin k → Name I) :=
  (exists_min_image univ (load words) univ_nonempty).choose

theorem minimum {k : ℕ} (words : Fin k → Name I) :
    2^Fintype.card I * load words (best words) ≤ k*4^Fintype.card I := by
  have h := (exists_min_image univ (load words) univ_nonempty).choose_spec.2
  calc
    _ = ∑ _ : Name I, load words (best words) := by
      rw [sum_const,card_univ,Fintype.card_fun,ZMod.card,smul_eq_mul]
    _ ≤ ∑ y, load words y := sum_le_sum h
    _ = _ := by simp only [load]; rw [sum_comm]; simp [weights]

private theorem powers {m L : ℕ} (hm : 16*L ≤ m) : (2^L)^4*16^m ≤ 27^m := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 8*L ≤ m by omega)
  rw [hr,pow_add,pow_add,← mul_assoc,pow_mul,pow_mul,← pow_mul,mul_comm L 4,pow_mul,
    ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

private theorem far {m L k u : ℕ} (hm : 16*L ≤ m) (hk : k < 2^L) (hl : 2^m*u ≤ k*4^m) :
    u^4 < 3^(3*m) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=16^m)
  calc
    _ = (2^m*u)^4 := by
      rw [mul_pow,← pow_mul,mul_comm m 4,pow_mul]
      rfl
    _ ≤ (k*4^m)^4 := Nat.pow_le_pow_left hl _
    _ = k^4 * (16^m * 16^m) := by
      rw [mul_pow,← pow_mul,mul_comm m 4,pow_mul,← mul_pow]
      rfl
    _ < (2^L)^4 * (16^m*16^m) := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left hk (by decide)) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,pow_mul 3 3 m,mul_comm (16^m) ((3^3)^m)]
      exact Nat.mul_le_mul_right _ (powers hm)

theorem next_far {k L : ℕ} (words : Fin k → Name I) (hm : 16*L ≤ Fintype.card I)
    (hk : k < 2^L) (i : Fin k) :
    Fintype.card I ≤ 4 * distance (words i) (best words) := by
  by_contra! h
  have ht : weight (words i) (best words) ≤ load words (best words) :=
    single_le_sum (f:=fun j => weight (words j) (best words)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (far hm hk (minimum words)).not_ge ((close h).trans (Nat.pow_le_pow_left ht _))

def greedy (I : Type) [Fintype I] [DecidableEq I] : (k : ℕ) → Fin k → Name I
  | 0 => Fin.elim0
  | k+1 => Fin.cons (best (greedy I k)) (greedy I k)

theorem separated {k L : ℕ} (hm : 16*L ≤ Fintype.card I) (hk : k ≤ 2^L) :
    ∀ i j : Fin k, i ≠ j → Fintype.card I ≤ 4 * distance (greedy I k i) (greedy I k j) := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp only [greedy,Fin.cons_zero,Fin.cons_succ]
    · exact fun h => (h rfl).elim
    · intro _; rw [symmetric]; exact next_far _ hm hk b
    · intro _; exact next_far _ hm hk a
    · intro h; exact ih (by omega) a b (fun he => h (congrArg Fin.succ he))

end DirectedSteiner.Clique.Names
