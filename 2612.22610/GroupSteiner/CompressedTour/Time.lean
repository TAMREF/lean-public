import GroupSteiner.CompressedTour.Route

/-! Finite blocks and periodic sums. An auxiliary nonnegative counter
increases by at most one in an idle slot. A jump consumes its accumulated
credit and resets the counter. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V G : Type} {X : Space V} {m n t : ℕ}

theorem rotate_sum {α : Type*} [AddCommMonoid α] [IsCancelAdd α]
    (f : ℕ → α) (hp : ∀ i, f (i+m) = f i) (t : ℕ) :
    ∑ i ∈ range m, f (i+t) = ∑ i ∈ range m, f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := sum_range_succ' (fun i => f (i+t)) m
    rw [sum_range_succ,zero_add,add_comm m t,hp,ih] at he
    apply add_right_cancel (b:=f t)
    rw [he]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show i+t.succ=i+1+t by omega]

theorem sum_chunks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (q m : ℕ) :
    ∑ a ∈ range q, ∑ i ∈ range m, f (a*m+i) = ∑ i ∈ range (q*m), f i := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ,ih,add_mul,one_mul,sum_range_add]

abbrev Line (V : Type) := ℕ → V × ℕ

def Fair (X : Space V) (a b : V × ℕ) :=
  X.dist a.1 b.1 + (b.2:ℝ) ≤ (a.2:ℝ)+1 ∧ (a.1 ≠ b.1 → b.2 = 0)

def jump (X : Space V) (y : Line V) (t : ℕ) := X.dist (y t).1 (y (t+1)).1
def travel (X : Space V) (y : Line V) (t m : ℕ) := ∑ i ∈ range m, jump X y (t+i)

variable (X : Space V) (y : Line V)

theorem travel_zero (t : ℕ) : travel X y t 0 = 0 := sum_range_zero _

theorem travel_succ (t m : ℕ) :
    travel X y t (m+1) = jump X y t + travel X y (t+1) m := by
  unfold travel
  rw [sum_range_succ',add_zero,add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show t+(i+1)=t+1+i by omega]

theorem travel_add (t m n : ℕ) :
    travel X y t (m+n) = travel X y t m + travel X y (t+m) n := by
  simp only [travel,sum_range_add,add_assoc]

theorem travel_chunks (t m q : ℕ) :
    ∑ a ∈ range q, travel X y (t+a*m) m = travel X y t (q*m) := by
  simpa only [travel,add_assoc] using sum_chunks (fun i => jump X y (t+i)) q m

theorem travel_nonneg (t m : ℕ) : 0 ≤ travel X y t m :=
  sum_nonneg fun _ _ => X.nonneg _ _

theorem travel_mono (t : ℕ) (h : m ≤ n) : travel X y t m ≤ travel X y t n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => X.nonneg _ _)

theorem travel_dist (t m : ℕ) :
    X.dist (y t).1 (y (t+m)).1 ≤ travel X y t m := by
  induction m generalizing t with
  | zero => simp [X.self,travel]
  | succ m ih =>
    rw [travel_succ,show t+m.succ = t+1+m by omega]
    exact (X.tri _ _ _).trans (add_le_add le_rfl (ih _))

variable {X y}

theorem travel_credit (hf : ∀ i, Fair X (y i) (y (i+1))) (t m : ℕ) :
    travel X y t m ≤ m + ((y t).2:ℝ) := by
  induction m generalizing t with
  | zero => simp [travel]
  | succ m ih =>
    rw [travel_succ,Nat.cast_succ]
    unfold jump
    linarith only [ih (t+1),(hf t).1]

theorem travel_short (hf : ∀ i, Fair X (y i) (y (i+1))) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i < m, jump X y (t+i) ≤ r) : travel X y t m ≤ m + r := by
  induction m generalizing t with
  | zero => simpa [travel] using hr
  | succ m ih =>
    rw [travel_succ,Nat.cast_succ]
    by_cases he : (y t).1 = (y (t+1)).1
    · rw [jump,he,X.self,zero_add]
      have hl := ih (t:=t+1) fun i hi => by
        rw [show t+1+i=t+(i+1) by omega]
        exact h _ (by omega)
      linarith
    · have hc := travel_credit hf (t+1) m
      rw [(hf t).2 he,Nat.cast_zero] at hc
      have ht := h 0 (by omega)
      rw [Nat.add_zero] at ht
      linarith only [ht,hc]

end GroupSteiner.Tour
