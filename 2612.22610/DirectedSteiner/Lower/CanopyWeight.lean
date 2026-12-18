import DirectedSteiner.Lower.CanopyTrace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem count_walk (c : Cost V) (t : Canopy V) :
    walkCost c t = ∑ e, (t.load e : ℝ) * c.val e := by
  have unit (A : Arcs V) :
      (∑ e, (if e ∈ A then (1:ℝ) else 0) * c.val e) = c.bill A := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,Cost.bill]
    simp
  induction t with
  | leaf e =>
    simp only [walkCost,Canopy.load_leaf,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact (unit _).symm
  | fork e a b ha hb =>
    simp only [walkCost,Canopy.load_fork,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      add_mul,sum_add_distrib,unit,ha,hb,add_assoc]

theorem trace_cost (c : Cost V) {A : Arcs V} {t : Canopy V} (h : t.Thin A) :
    walkCost c t ≤ c.bill A := by
  rw [count_walk]
  calc
    _ ≤ ∑ e, if e ∈ A then c.val e else 0 := by
      refine sum_le_sum fun e _ => ?_
      have he := h e
      split
      · rename_i hm
        rw [ite_eq_left hm] at he
        exact mul_le_of_le_one_left (c.pos _) (by exact_mod_cast he)
      · rename_i hm
        rw [ite_eq_right hm] at he
        simp [Nat.eq_zero_of_le_zero he]
    _ = _ := by simp [Cost.bill]

end DirectedSteiner.Rounding.Prize
