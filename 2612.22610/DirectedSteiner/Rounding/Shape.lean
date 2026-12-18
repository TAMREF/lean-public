import DirectedSteiner.Rounding.Spend

/-! A shape with b children before the last layer and d at the last layer. Its budget charges a final step only at the discounted rate. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Shape
variable {j b d : ℕ}

def widths (j b d i : ℕ) := if i < j then d*b^(j-i-1) else 1
def arities (j b d i : ℕ) := if i+1 = j then d else b

def grid (hj : 0 < j) (hb : 0 < b) (hd : 0 < d) : Shape where
  levels := j
  pos := hj
  width := widths j b d
  arity := arities j b d
  unit := ite_eq_right (lt_irrefl j)
  wide := by intro i; unfold widths; split <;> positivity
  many := by intro i; unfold arities; split <;> positivity
  split := by
    intro i hi
    rw [widths,ite_eq_left hi,widths,arities]
    by_cases he : i+1 = j
    · subst j; simp
    · rw [ite_eq_left (by omega),ite_eq_right he,show j-i-1 = j-(i+1)-1+1 by omega,pow_succ,mul_assoc]

theorem top (hj : 0 < j) (hb : 0 < b) (hd : 0 < d) :
    (grid hj hb hd).width 0 = d*b^(j-1) := by simp [grid,widths,hj]

theorem budget_eq (hj : 0 < j) (hb : 0 < b) (hd : 0 < d) (q : ℝ) :
    budget (grid hj hb hd) q = 2 * (((j:ℝ)-1)*b + q*d) := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [budget,grid,arities,Allocation.price]
    rw [sum_range_succ]
    simp only [eq_self,ite_true]
    have he : (∑ i ∈ range j, (if i+1 = j+1 then q else 1) *
        (2 * ((if i+1 = j+1 then d else b : ℕ) : ℝ))) =
        ∑ _i ∈ range j, 2 * (b:ℝ) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [ite_eq_right (show i+1 ≠ j+1 by omega),ite_eq_right (show i+1 ≠ j+1 by omega),one_mul]
    erw [he]
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]; ring

end Shape
end DirectedSteiner.Rounding
