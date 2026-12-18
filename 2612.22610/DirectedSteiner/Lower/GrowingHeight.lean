import DirectedSteiner.Lower.HierarchyDepth

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def Dominates (g : ℝ → ℕ → ℝ) :=
  ∀ A K c δ : ℝ, 0 < A → 0 < K → 0 < c → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ H k : ℕ, 1 ≤ H → (H:ℝ) ≤ (lg n)^(1-δ) →
      1 ≤ k → k ≤ n → K*H*lg (2*(k:ℝ)) ≤ (n:ℝ)^(c/((H:ℝ)*g A H))

private theorem growing_log : Tendsto lg atTop atTop :=
  Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)

private theorem growing_cube {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, x^3 ≤ two (c*x^b) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop hb).bound (by positivity : 0 < c * Real.log 2 / 3)]
    with x hx h
  have hx' : 0 < x := zero_lt_one.trans_le hx
  change ‖Real.log x‖ ≤ c * Real.log 2 / 3 * ‖x^b‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg hx),Real.norm_of_nonneg (by positivity)] at h
  calc
    x^3 = two (lg x * (↑(3:ℕ):ℝ)) := by rw [← two_pow,two_log hx']
    _ ≤ _ := by
      apply two_mono.monotone
      rw [lg,Real.logb]
      push_cast
      field_simp
      linarith only [h]

private theorem growing_general {g : ℝ → ℕ → ℝ}
    (hloss : ∀ A b : ℝ, 0 < A → 0 < b →
      ∀ᶠ x : ℝ in atTop, ∀ H : ℕ, 1 ≤ H → (H:ℝ) ≤ x → 0 < g A H ∧ g A H ≤ x^b) :
    Dominates g := by
  intro A K c δ ha hk hc hd
  let b := δ/2
  have hb : 0 < b := by unfold b; positivity
  have ht : Tendsto (fun n : ℕ => lg n) atTop atTop :=
    growing_log.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_ge_atTop (2*K)),
    ht.eventually (growing_cube hc hb),ht.eventually (hloss A b ha hb)]
    with n hn hxK hcube hfit H k hH hH' hm hmn
  let x := lg n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hn']
  have hx : 1 ≤ x := Encoding.log_one hn'
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hHx : (H:ℝ) ≤ x :=
    (hH'.trans (Real.rpow_le_rpow_of_exponent_le hx
      (show 1-δ ≤ 1 by linarith only [hd]))).trans_eq (Real.rpow_one _)
  obtain ⟨hg,hgx⟩ := hfit H hH hHx
  have hcost : (H:ℝ)*g A H*x^b ≤ x := by
    have h₁ := mul_le_mul hH' hgx hg.le (by positivity)
    apply (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x^b by positivity)).trans_eq
    change x^(1-δ) * x^b * x^b = x
    rw [← Real.rpow_add hx',← Real.rpow_add hx',show 1-δ+b+b = 1 by unfold b; ring,
      Real.rpow_one]
  have hlog : lg (2*(k:ℝ)) ≤ x + x := by
    have h : 2*(k:ℝ) ≤ (n:ℝ)*(n:ℝ) :=
      mul_le_mul hn' (Nat.cast_le.mpr hmn) (by positivity) hn₀.le
    exact (log_mono (by positivity) h).trans_eq (Real.logb_mul hn₀.ne' hn₀.ne')
  calc
    _ ≤ K*x*(x+x) := by
      apply (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ K*H)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHx hk.le) (by positivity)
    _ = (2*K)*x^2 := by ring
    _ ≤ x*x^2 := mul_le_mul_of_nonneg_right hxK (sq_nonneg x)
    _ = x^3 := by ring
    _ ≤ two (c*x^b) := hcube
    _ ≤ _ := by
      rw [← SAT.real_two hn₀]
      apply two_mono.monotone
      change c*x^b ≤ c / ((H:ℝ)*g A H) * x
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact (show c*x^b*((H:ℝ)*g A H) = c*((H:ℝ)*g A H*x^b) by ring).le.trans
        (mul_le_mul_of_nonneg_left hcost hc.le)

theorem growing_basic :
    Dominates (fun A H => two (A * Real.sqrt (lg H * lg (lg H)))) := by
  apply growing_general
  intro A b ha hb
  filter_upwards [eventually_ge_atTop (2:ℝ),growing_log.eventually (eventually_ge_atTop 2),
    growing_log.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=1)).bound
      (by positivity : 0 < (b/A)^2))] with x hx hl h H hH hHx
  have hx' : 0 < x := by linarith only [hx]
  have hl' : 0 < lg x := by linarith only [hl]
  have hl₂ : 1 ≤ lg (lg x) := Encoding.log_one hl
  change ‖lg (lg x)^1‖ ≤ (b/A)^2 * ‖lg x‖ at h
  rw [pow_one,Real.norm_of_nonneg (by positivity : 0 ≤ lg (lg x)),
    Real.norm_of_nonneg hl'.le] at h
  refine ⟨two_pos _,?_⟩
  rw [← SAT.real_two hx']
  apply two_mono.monotone
  apply (le_div_iff₀' ha).mp
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hbound : lg H * lg (lg H) ≤ lg x * lg (lg x) := by
    rcases eq_or_lt_of_le hH with rfl|hH'
    · simp [lg]
      exact mul_nonneg hl'.le (zero_le_one.trans hl₂)
    have hH₂ : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
    have hH₁ := Encoding.log_one hH₂
    have h₁ := log_mono (by positivity) hHx
    apply (mul_le_mul_of_nonneg_left (log_mono (zero_lt_one.trans_le hH₁) h₁)
      (zero_le_one.trans hH₁)).trans
    exact mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hl₂)
  exact (hbound.trans (mul_le_mul_of_nonneg_left h hl'.le)).trans_eq (by ring)

theorem growing_rapid :
    Dominates (fun A H => two (A * (lg (lg (4*(H:ℝ))))^2)) := by
  apply growing_general
  intro A b ha hb
  have ht : Tendsto (fun x : ℝ => lg (4*x)) atTop atTop :=
    growing_log.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop (4:ℝ),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=2)).bound
      (by positivity : 0 < b/(2*A)))] with x hx h H hH hHx
  have hx' : 0 < x := by linarith only [hx]
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h4 : lg 4 = 2 := by
    have h2 : two 2 = 4 := by unfold two; rw [Real.rpow_two]; norm_num
    rw [← h2,log_two]
  have hl : 2 ≤ lg (4*(H:ℝ)) := h4.symm.le.trans
    (log_mono (by norm_num) (by linarith only [hH']))
  have hm := log_mono (by positivity) (mul_le_mul_of_nonneg_left hHx
    (by norm_num : (0:ℝ) ≤ 4))
  have hu : lg (4*x) ≤ 2*lg x :=
    (log_mono (by positivity) (mul_le_mul_of_nonneg_right hx hx'.le)).trans_eq
      ((Real.logb_mul hx'.ne' hx'.ne').trans (show lg x + lg x = 2*lg x by ring))
  change ‖lg (lg (4*x))^2‖ ≤ b/(2*A) * ‖lg (4*x)‖ at h
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg
    (show 0 ≤ lg (4*x) by linarith only [hl,hm])] at h
  refine ⟨two_pos _,?_⟩
  rw [← SAT.real_two hx']
  apply two_mono.monotone
  apply (le_div_iff₀' ha).mp
  have hsq := pow_le_pow_left₀ (zero_le_one.trans (Encoding.log_one hl))
    (log_mono (by linarith only [hl]) hm) 2
  exact ((hsq.trans h).trans (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ b/(2*A)))).trans_eq (by ring)

end DirectedSteiner.Lower
