import DirectedSteiner.SAT.Width

/-! Explicit subpolynomial overhead. The cube of the logarithm of L
is little-o of L, so the rounded integer exponent is little-o of log s. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


open Filter

variable {s : ℕ}

theorem real_two {x : ℝ} (hx : 0 < x) (a : ℝ) : two (a * lg x) = x ^ a := by
  rw [mul_comm]
  unfold two
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact congrArg (fun z : ℝ => z^a) (two_log hx)

theorem log_bits (hs : 0 < s) : lg s ≤ bits s := by
  apply (le_two (show (0:ℝ)<s by positivity)).mp
  rw [two_nat]
  exact_mod_cast (show s ≤ 4*s by omega).trans (order_lower s)

theorem clog_real (hs : 1 < s) : (Nat.clog 2 s:ℝ) ≤ 1 + lg s := by
  have h := Nat.clog_pos (by decide : 1 < 2) hs
  have hm : (2:ℝ)^(Nat.clog 2 s-1) ≤ s := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self 2 hs).le
  have he := (two_le (show (0:ℝ)<s by positivity)).mp
    (show two (↑(Nat.clog 2 s-1:ℕ)) ≤ s by rw [two_nat]; exact hm)
  rw [Nat.cast_sub h,Nat.cast_one] at he
  linarith

theorem bits_log (hs : 2 ≤ s) : (bits s:ℝ) ≤ 4*lg s := by
  have hm := clog_real (show 1 < 4*s by omega)
  rw [Nat.cast_mul,show (↑(4:ℕ):ℝ) = 4 by norm_num] at hm
  have h : lg (4*s) = 2+lg s := by
    rw [show (4:ℝ) = two (2:ℝ) by rw [show (2:ℝ)=1+1 by norm_num,two_add,two_one]; norm_num]
    exact (Real.logb_mul (two_pos _).ne' (by positivity : (s:ℝ) ≠ 0)).trans
      (congrArg (· + lg s) (log_two _))
  rw [h] at hm
  unfold bits
  linarith [Encoding.log_one (by exact_mod_cast hs : (2:ℝ) ≤ s)]

theorem bits_top : Tendsto (fun s : ℕ => (bits s:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  exact (eventually_gt_atTop (0:ℕ)).mono (fun _ hs => log_bits hs)

theorem log_overhead (s : ℕ) : lg (overhead s) = 2560*exponent s := by
  have h : (overhead s:ℝ) = two (↑(256*exponent s*10:ℕ)) := by
    rw [overhead,width,← pow_mul,two_nat]
    push_cast; rfl
  rw [h,log_two]; push_cast; ring

def shape (x : ℝ) := x^((2:ℝ)/3) * lg x

theorem shape_cube {x : ℝ} (hx : 0 ≤ x) : (x^((2:ℝ)/3))^3 = x^2 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem sharp_overhead (hs : 0 < s) :
    (overhead s:ℝ) ≤ two (20480 * shape (bits s)) := by
  have hl := bits_lower hs
  have ht := clog_real hl
  have hlog := Encoding.log_one (by exact_mod_cast hl : (2:ℝ) ≤ bits s)
  have hx : (vars s:ℝ)^2 ≤ 4*(bits s:ℝ)^((2:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,shape_cube (by positivity)]
    have hm : vars s^3 ≤ 8*bits s := cube_upper hs
    rw [← pow_mul,mul_comm (2:ℕ) 3,pow_mul]
    exact_mod_cast ((Nat.pow_le_pow_left hm 2).trans_eq
      (show (8*bits s)^2 = 4^3*bits s^2 by ring))
  have hp : 0 < overhead s := by unfold overhead width; positivity
  apply (le_two (Nat.cast_pos.mpr hp)).mpr
  rw [log_overhead,exponent,Nat.cast_mul,Nat.cast_pow]
  have hm : (smallLog s:ℝ) ≤ 2 * lg (bits s) := by unfold smallLog; linarith
  have hb := mul_le_mul hx hm (by positivity) (by positivity)
  unfold shape
  linarith only [hb]

theorem shape_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, shape x ≤ a*x := by
  filter_upwards [(Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=3)).def
    (pow_pos ha 3),eventually_ge_atTop (2:ℝ)] with x h hx
  have hh := Encoding.log_one hx
  have hp : 0 ≤ x := by linarith
  change ‖lg x ^ 3‖ ≤ a^3 * ‖x‖ at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ lg x ^ 3),Real.norm_of_nonneg hp] at h
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [shape,mul_pow,shape_cube hp]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg x)).trans_eq (by ring)

theorem subpolynomial {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℕ in atTop, (overhead s:ℝ) ≤ (s:ℝ)^a := by
  filter_upwards [bits_top.eventually (shape_small (a:=a/81920) (by positivity)),
    eventually_ge_atTop (2:ℕ)] with s hx hs
  apply (sharp_overhead (by omega : 0 < s)).trans
  rw [← real_two (by positivity)]
  apply two_mono.monotone
  linarith only [hx,mul_le_mul_of_nonneg_left (bits_log hs) ha.le]

end DirectedSteiner.SAT
