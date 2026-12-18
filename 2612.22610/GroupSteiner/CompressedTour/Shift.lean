import GroupSteiner.CompressedTour.Long
import GroupSteiner.CompressedTour.Description

/-! Choose a single shift after bounding each slot's failure probability.
This interchanges the two finite averages in the paper. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V : Type} [Fintype V] {X : Space V} {C : Layout} {y : Line V} {r : V}

def Good (X : Space V) (C : Layout) (y : Line V) (d t s l : ℕ) :=
  (∀ j < d, Short X C y (j+1) (t+base C (j+1) l)) ∧ 4*info X C y d t l ≤ s

theorem Good.short {d t s l : ℕ} (h : Good X C y (d+1) t s l)
    (hl : l < C.span (d+1)) : Short X C y (d+1) t := by
  simpa only [base_zero hl,add_zero] using h.1 d (Nat.lt_succ_self d)

theorem Good.child {d t i s l : ℕ} (h : Good X C y (d+1) t s (i*C.span d+l))
    (hl : l < C.span d) :
    pairCharge X C y d t i ≤ s ∧
      Good X C y d (t+i*C.span d) (s-pairCharge X C y d t i) l := by
  have hi := (info_child X C y d t i hl).trans h.2
  refine ⟨by omega,?_,by omega⟩
  intro j hj
  have he := h.1 j (by omega)
  rw [base_add hj,← add_assoc] at he
  exact he

theorem info_failure (H : Circuit X C r y) (hn : Fintype.card V ≤ C.n) (l : ℕ) :
    ∑ i ∈ range C.M, hit (¬ 4*info X C y C.D i l ≤ C.P.S) ≤ (C.M:ℝ)/8 := by
  have hb := C.b_pos
  have hi : ∑ i ∈ range C.M, (info X C y C.D i l:ℝ) ≤ (C.M:ℝ)*(18*C.P.b) := by
    exact_mod_cast info_sum H hn l
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 256*C.P.b by positivity)
  rw [mul_sum]
  apply le_trans _ (hi.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) C.M) hb.le]))
  apply sum_le_sum
  intro i _
  unfold hit
  split
  · rename_i he
    rw [mul_one]
    unfold Search.Params.S at he
    exact_mod_cast (by omega : 256*C.P.b ≤ info X C y C.D i l)
  · simp

theorem slot_failure (H : Circuit X C r y) (hn : Fintype.card V ≤ C.n) (l : ℕ) :
    ∑ i ∈ range C.M, hit (¬ Good X C y C.D i C.P.S l) ≤ (C.M:ℝ)/4 := by
  have hi := info_failure H hn l
  have hl := long_total H (fun j => base C (j+1) l)
  apply le_trans _ ((add_le_add hi hl).trans_eq (by ring))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hb : 4*info X C y C.D i l ≤ C.P.S
  · rw [hit_not (not_not.mpr hb),zero_add]
    apply hit_exists
    intro h
    by_contra! he
    exact h ⟨fun j hj => he j (mem_range.mpr hj),hb⟩
  · rw [hit_of hb]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => hit_nonneg _)
    unfold hit
    split <;> norm_num

theorem shift (H : Circuit X C r y) (hn : Fintype.card V ≤ C.n) :
    ∃ t < C.M, ∑ l ∈ range C.M, hit (¬ Good X C y C.D t C.P.S l) ≤ (C.M:ℝ)/4 := by
  have he := sum_le_sum (s:=range C.M) (fun l _ => slot_failure H hn l)
  rw [sum_comm] at he
  obtain ⟨t,ht,h⟩ := exists_le_of_sum_le (show (range C.M).Nonempty from ⟨0,mem_range.mpr C.M_pos⟩) he
  exact ⟨t,mem_range.mp ht,h⟩

end GroupSteiner.Tour
