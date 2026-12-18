import DirectedSteiner.Tradeoff.Scale

/-! The list of scales is computed from the input size alone. Its last
fast member is used only for analysis. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT
namespace Saving

variable {P : Saving} {s l : ℕ}

def levels (P : Saving) (s : ℕ) :=
  ((range (Nat.log 2 (P.cut s)+1)).image (fun i => (2:ℕ)^i)).filter
    fun l : ℕ => P.low s ≤ l ∧ l ≤ P.cut s

theorem trials (P : Saving) (s : ℕ) : (P.levels s).card ≤ Nat.log 2 (P.cut s)+1 :=
  (card_filter_le _ _).trans (card_image_le.trans_eq (card_range _))

theorem member : l ∈ P.levels s ↔ (∃ i : ℕ, 2^i = l) ∧ P.low s ≤ l ∧ l ≤ P.cut s := by
  rw [levels,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨i,_,h⟩,hl⟩
    exact ⟨⟨i,h⟩,hl⟩
  · rintro ⟨⟨i,rfl⟩,he,hl⟩
    exact ⟨⟨i,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) hl)),rfl⟩,he,hl⟩

def first (P : Saving) (s : ℕ) := 2^Nat.clog 2 ⌈P.low s⌉₊

theorem first_ge (P : Saving) (s : ℕ) : P.low s ≤ P.first s :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem first_le (P : Saving) (hs : 0 < s) : (P.first s:ℝ) ≤ 2*P.low s := by
  have hl := P.low_pos hs
  by_cases h : 1 < ⌈P.low s⌉₊
  · have hc := Nat.clog_pos (by decide : 1 < 2) h
    have hp := Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self 2 h)
    rw [first,← Nat.succ_pred_eq_of_pos hc,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hp.le (by norm_num)
  · have hz : P.first s ≤ 1 := by
      unfold first
      have he : Nat.clog 2 ⌈P.low s⌉₊ ≤ 0 :=
        Nat.clog_le_of_le_pow (show ⌈P.low s⌉₊ ≤ 2^0 from le_of_not_gt h)
      rw [Nat.eq_zero_of_le_zero he,pow_zero]
    have hn : (P.first s:ℝ) ≤ 1 := by exact_mod_cast hz
    linarith

def index (l : ℕ) := 1207*l

theorem index_ge (l : ℕ) : l ≤ index l := by unfold index; omega
theorem index_val (l : ℕ) : (index l:ℝ) = 1207*l := by unfold index; push_cast; rfl

variable {B : Bounds}

def Fast (P : Saving) (B : Bounds) (s l : ℕ) := B.time P.θ (index l) ≤ P.cut s

theorem Fast.below (hf : P.Fast B s l) : l ≤ P.cut s :=
  (index_ge _).trans (Nat.cast_le (α:=ℝ) |>.mp ((B.time_lower ..).trans hf))

theorem last_fast (hf : P.Fast B s (P.first s)) :
    ∃ l ∈ P.levels s, P.Fast B s l ∧ ¬P.Fast B s (2*l) := by
  let H := (P.levels s).filter (P.Fast B s)
  have hh : H.Nonempty := ⟨P.first s,mem_filter.mpr
    ⟨member.mpr ⟨⟨_,rfl⟩,P.first_ge s,hf.below⟩,hf⟩⟩
  let t := H.max' hh
  obtain ⟨hl,hf'⟩ := mem_filter.mp (max'_mem H hh)
  refine ⟨t,hl,hf',?_⟩
  intro ha
  obtain ⟨⟨i,hi⟩,hs,_⟩ := member.mp hl
  change 2^i = t at hi
  have ht : 0 < t := hi ▸ pow_pos (by decide) _
  have hx : 2*t ∈ H := mem_filter.mpr ⟨member.mpr
    ⟨⟨i+1,by rw [pow_succ',hi]⟩,hs.trans (Nat.cast_le.mpr (by omega)),ha.below⟩,ha⟩
  exact (show t < 2*t by omega).not_ge (le_max' H _ hx)

end Saving
end DirectedSteiner.Tradeoff
