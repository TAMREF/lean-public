import GroupSteiner.CompressedTour.Circuit

/-! Charging long blocks. We count over cyclic shifts for a fixed slot.
This suffices for the final averaging, and the reset rule also covers a
block meeting the seam of two consecutive periods. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V : Type} {X : Space V} {C : Layout} {y : Line V} {r : V}

def hit (p : Prop) : ℝ := if p then 1 else 0

theorem hit_nonneg (p : Prop) : 0 ≤ hit p := by unfold hit; split <;> norm_num

theorem hit_of {p : Prop} (h : p) : hit p = 1 := ite_eq_left h

theorem hit_not {p : Prop} (h : ¬p) : hit p = 0 := ite_eq_right h

theorem hit_exists {ι : Type*} (s : Finset ι) (f : ι → Prop)
    {p : Prop} (h : p → ∃ i ∈ s, f i) : hit p ≤ ∑ i ∈ s, hit (f i) := by
  by_cases hp : p
  · obtain ⟨i,hi,hf⟩ := h hp
    exact (le_of_eq ((hit_of hp).trans (hit_of hf).symm)).trans
      (single_le_sum (f:=fun i => hit (f i)) (fun i _ => hit_nonneg _) hi)
  · rw [hit_not hp]
    exact sum_nonneg fun _ _ => hit_nonneg _

def Short (X : Space V) (C : Layout) (y : Line V) (d t : ℕ) :=
  travel X y t (C.span d) ≤ 2*C.R d

theorem jump_periodic (H : Circuit X C r y) (i : ℕ) :
    jump X y (i+C.M) = jump X y i := by
  rw [jump,jump,H.periodic,show i+C.M+1=i+1+C.M by omega,H.periodic]

theorem long_witness (H : Circuit X C r y) (d t : ℕ) (hl : ¬ Short X C y d t) :
    ∃ i ∈ range (C.span d), C.R d < jump X y (t+i) := by
  by_contra! h
  have hh := travel_short H.fair (t:=t) (m:=C.span d) (C.R_pos d).le
    (fun i hi => h i (mem_range.mpr hi))
  apply hl
  exact hh.trans_eq (by rw [two_mul]; rfl)

theorem long_level (H : Circuit X C r y) (d t : ℕ) :
    ∑ i ∈ range C.M, hit (¬ Short X C y d (i+t)) ≤
      ∑ i ∈ range C.M, C.R d * hit (C.R d < jump X y i) := by
  let f := fun j => hit (C.R d < jump X y j)
  calc
    _ ≤ ∑ i ∈ range C.M, ∑ j ∈ range (C.span d), f (i+t+j) :=
      sum_le_sum fun i _ => hit_exists _ (fun j => C.R d < jump X y (i+t+j))
        (long_witness H d (i+t))
    _ = ∑ _j ∈ range (C.span d), ∑ i ∈ range C.M, f i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [add_assoc]
      exact rotate_sum f (fun i => by simp only [f,jump_periodic H]) (t+j)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,← mul_sum]; rfl

theorem geometric (C : Layout) (d : ℕ) :
    ∑ i ∈ range d, C.R (i+1) ≤ 2*C.R d := by
  induction d with
  | zero => simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (C.R_pos 0).le
  | succ d ih =>
    have hq : (2:ℝ) ≤ C.P.q := by exact_mod_cast (by have := C.P.q_ge; omega : 2 ≤ C.P.q)
    have hm : 2*C.R d ≤ C.R (d+1) := by
      rw [C.R_succ]; exact mul_le_mul_of_nonneg_right hq (C.R_pos d).le
    rw [sum_range_succ]
    linarith

theorem per_jump (C : Layout) {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    ∑ i ∈ range d, C.R (i+1) * hit (C.R (i+1) < a) ≤ 2*a := by
  induction d with
  | zero => simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha
  | succ d ih =>
    by_cases h : C.R (d+1) < a
    · apply le_trans _ ((geometric C (d+1)).trans (mul_le_mul_of_nonneg_left h.le (by norm_num)))
      apply sum_le_sum
      intro i _
      unfold hit
      split
      · simp
      · rw [mul_zero]; exact (C.R_pos _).le
    · rw [sum_range_succ,hit_not h,mul_zero,add_zero]; exact ih

theorem long_total (H : Circuit X C r y) (off : ℕ → ℕ) :
    ∑ i ∈ range C.M, ∑ d ∈ range C.D, hit (¬ Short X C y (d+1) (i+off d)) ≤ (C.M:ℝ)/8 := by
  rw [sum_comm]
  apply (sum_le_sum (s:=range C.D) (fun d _ => long_level H (d+1) (off d))).trans
  rw [sum_comm]
  apply (sum_le_sum (s:=range C.M) (fun i _ =>
    per_jump C (a:=jump X y i) (X.nonneg _ _) C.D)).trans
  rw [← mul_sum]
  have hc := H.cost
  simp only [travel,zero_add] at hc
  linarith only [hc]

end GroupSteiner.Tour
