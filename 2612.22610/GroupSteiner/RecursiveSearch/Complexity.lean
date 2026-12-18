import GroupSteiner.RecursiveSearch.LocalTime

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {P : Params} {s h x k : ℕ} {E G : Type*}

theorem slots_step (R : Finset (Request E G)) (x h : ℕ)
    (w v : Request E G → ℕ) {a b : ℕ} (ha : a ≤ b)
    (hw : ∀ r, w r ≤ v r * b) :
    a + ∑ r ∈ R, cost x h w r ≤ (1 + ∑ r ∈ R, cost x h v r)*b := by
  rw [add_mul,one_mul,sum_mul]
  refine Nat.add_le_add ha (sum_le_sum (fun r _ => ?_))
  unfold cost
  split
  · exact hw r
  · simp

theorem basic_slots (P : Params) (k : ℕ) : k+1 ≤ allowance P k :=
  ((count_le_scale P k).trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide) _)

def totalDegree := searchDegree + (scaleDegree+1)*20

private theorem compose {b c d r i : ℕ} (h : 1 < b) (hc : c ≤ b^r) (hd : d ≤ b^i) :
    c*(d+1)^20 ≤ b^(r+(i+1)*20) := by
  rw [pow_add,pow_mul _ (i+1)]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_left (pow_inc h hd) _)

theorem slots_root (P : Params) (k : ℕ) :
    capacity P k P.S (A*P.S) * allowance P k ≤ polyBase P k ^ totalDegree := by
  have hb : 1 < polyBase P k :=
    (show 1 < 2^P.b by simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 2) P.b_pos).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact compose hb (capacity_root P k) (scale_pow P k)

end GroupSteiner.Search
