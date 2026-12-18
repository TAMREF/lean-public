import GroupSteiner.CompressedTour.GapSize

/-! A bottom-up budget estimate. For arbitrary outer endpoints we charge
their exact displacement separately. The remaining overhead accounts for
all internal displacements and rounding, level by level. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour.Layout

variable (C : Layout) {d : ℕ}

def up (d : ℕ) (a : ℝ) := ⌈a / C.unit d⌉₊

theorem up_ge (d : ℕ) (a : ℝ) : a ≤ C.up d a * C.unit d :=
  (div_le_iff₀ (C.unit_pos d)).mp (Nat.le_ceil _)

theorem up_le (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    C.up d a * C.unit d ≤ a + C.unit d := by
  have hh := Nat.ceil_lt_add_one (div_nonneg ha (C.unit_pos d).le)
  have hm := (mul_lt_mul_of_pos_right hh (C.unit_pos d)).le
  rwa [add_mul,one_mul,div_mul_cancel₀ a (C.unit_pos d).ne'] at hm

def overhead (d : ℕ) :=
  ((d:ℝ)+1) * (4*(C.R d / C.P.b) + 3*C.unit d)

theorem covers_unit (d : ℕ) : C.unit d ≤ C.overhead d := by
  have h := div_pos (C.R_pos d) C.b_pos
  have hu := C.unit_pos d
  unfold overhead
  exact le_trans (by linarith : C.unit d ≤ 4*(C.R d / C.P.b)+3*C.unit d)
    (le_mul_of_one_le_left (by positivity) (by simp))

theorem overhead_step (d : ℕ) :
    (C.P.q:ℝ)*(C.overhead d + 2*C.rho d) + 2*C.rho d +
        2*C.unit d + C.unit (d+1) ≤ C.overhead (d+1) := by
  have hq : (1:ℝ) ≤ C.P.q := by exact_mod_cast C.P.q_pos
  have h₁ := le_mul_of_one_le_left (C.rho_nonneg d) hq
  have h₂ := le_mul_of_one_le_left (C.unit_pos d).le hq
  have h₃ := mul_le_mul_of_nonneg_left (C.rho_bound d) C.q_pos.le
  unfold overhead
  rw [C.R_succ,C.unit_succ,Nat.cast_succ,mul_div_assoc (C.P.q:ℝ)]
  linarith only [h₁,h₂,h₃]

theorem overhead_cap (hd : d ≤ C.D) : C.overhead d ≤ 14*C.R d := by
  have h₁ : (d:ℝ)+1 ≤ 2*C.P.b := by
    exact_mod_cast (by have := C.depth; have := C.positive; omega : d+1 ≤ 2*C.P.b)
  have h₂ : (d:ℝ)+1 ≤ 2*(C.D:ℝ)^2 := by
    exact_mod_cast (show d+1 ≤ 2*C.D^2 by nlinarith [C.positive])
  have ha := mul_le_mul_of_nonneg_right h₁ (div_pos (C.R_pos d) C.b_pos).le
  have hb := mul_le_mul_of_nonneg_right h₂ (C.unit_pos d).le
  rw [mul_assoc,mul_div_cancel₀ _ C.b_pos.ne'] at ha
  rw [unit,mul_assoc,mul_div_cancel₀ _ (pow_pos C.D_pos 2).ne'] at hb
  unfold overhead unit
  linarith only [ha,hb]

theorem cap_eq (d : ℕ) : (C.cap:ℝ) * C.unit d = 32*C.R d := by
  unfold cap unit
  have := C.D_pos
  push_cast
  field_simp

theorem cap_of_price {n : ℕ} (h : (n:ℝ)*C.unit d ≤ 32*C.R d) : n ≤ C.cap := by
  rw [← C.cap_eq] at h
  exact_mod_cast le_of_mul_le_mul_right h (C.unit_pos d)

theorem finer {n m : ℕ} (h : (n:ℝ)*C.unit d ≤ m*C.unit (d+1)) : n ≤ C.P.q*m := by
  rw [C.unit_succ,← mul_assoc,mul_comm (m:ℝ)] at h
  exact_mod_cast le_of_mul_le_mul_right h (C.unit_pos d)

end GroupSteiner.Tour.Layout
