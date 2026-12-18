import DirectedSteiner.Lower.Communication
import DirectedSteiner.Lower.EnvelopeOne

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 22000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem rapid_argument :
    Tendsto (fun x : ℝ => lg (4*x)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))

private theorem rapid_absorb {C₁ C₂ γ : ℝ} (hl : 0 ≤ γ) (h₁ : 0 < C₁) (h₂ : 0 < C₂) :
    ∀ᶠ x : ℝ in atTop, ∀ ρ : ℝ, 1 ≤ ρ → lg ρ ≤ C₁*x^γ + C₂*lg x →
      lg (2*ρ) ≤ x^γ * two ((lg (lg (4*x)))^2) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),rapid_argument.eventually (eventually_ge_atTop 4),
    rapid_argument.eventually (eventually_ge_atTop (1+C₁+C₂))] with x hx ht hc ρ hr hb
  let t := lg (4*x)
  change 4 ≤ t at ht
  have ht' : 0 < t := by linarith
  have hy : 2 ≤ lg t := by
    apply (two_le ht').mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith
  have hs : t^2 ≤ two ((lg t)^2) := by
    have he : t^2 = two (lg t * (↑(2:ℕ):ℝ)) := by rw [← two_pow,two_log ht']
    rw [he]
    apply two_mono.monotone
    push_cast
    nlinarith
  have hp := Real.one_le_rpow hx hl
  have hu := le_mul_of_one_le_right (zero_le_one.trans hp) (show 1 ≤ t by linarith)
  have hv : lg x ≤ x^γ*t :=
    (log_mono (zero_lt_one.trans_le hx) (show x ≤ 4*x by linarith)).trans
      (le_mul_of_one_le_left ht'.le hp)
  have hm : lg (2*ρ) = 1 + lg ρ := by
    rw [← two_one]
    exact (Real.logb_mul (two_pos _).ne' (by linarith : ρ ≠ 0)).trans
      (congrArg (· + lg ρ) (log_two _))
  calc
    _ ≤ x^γ * ((1+C₁+C₂)*t) := by
      rw [hm]
      linarith only [hb,hp.trans hu,mul_le_mul_of_nonneg_left hu h₁.le,
        mul_le_mul_of_nonneg_left hv h₂.le]
    _ ≤ x^γ * t^2 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hc ht'.le).trans_eq (sq t).symm) (zero_le_one.trans hp)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (zero_le_one.trans hp)

private theorem rapid_growth {A γ : ℝ} (ha : 0 < A) (hu : γ < 1) :
    ∀ᶠ x : ℝ in atTop, 1 < x^(1-γ) / two (A * (lg (lg (4*x)))^2) := by
  have hd : 0 < 1-γ := sub_pos.mpr hu
  filter_upwards [eventually_ge_atTop (4:ℝ),rapid_argument.eventually
    ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=2)).bound
      (by positivity : 0 < (1-γ)/(4*A)))] with x hx hsmall
  have hx' : 0 < x := by linarith
  have hlog : 0 < lg x := zero_lt_one.trans_le (Encoding.log_one (by linarith))
  have ht : 0 < lg (4*x) := zero_lt_one.trans_le (Encoding.log_one (by linarith))
  have hb : lg (4*x) ≤ 2*lg x := by
    apply (log_mono (by positivity) (show 4*x ≤ x^2 by nlinarith)).trans_eq
    unfold lg
    rw [Real.logb_pow]
    norm_num
  change ‖(lg (lg (4*x)))^2‖ ≤ (1-γ)/(4*A) * ‖lg (4*x)‖ at hsmall
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg ht.le] at hsmall
  rw [lt_div_iff₀ (two_pos _),one_mul,← SAT.real_two hx',two_mono.lt_iff_lt]
  calc
    _ ≤ A * ((1-γ)/(4*A) * (2*lg x)) := mul_le_mul_of_nonneg_left
      (hsmall.trans (mul_le_mul_of_nonneg_left hb (by positivity))) ha.le
    _ = (1-γ)*lg x / 2 := by field_simp; ring
    _ < _ := half_lt_self (mul_pos hd hlog)

private theorem rapid_product {x y γ A b r : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hr : r ≤ x^γ * two b) (h : x*x / two (A*b) ≤ y*r) :
    x^(1-γ) / two ((A+1)*b) * x ≤ y := by
  have hp := Real.rpow_pos_of_pos hx γ
  have he := two_pos (A*b)
  have hb := two_pos b
  rw [Real.rpow_sub hx,Real.rpow_one,add_mul,one_mul,two_add]
  apply le_of_mul_le_mul_right _ (mul_pos hp hb)
  calc
    _ = x*x / two (A*b) := by field_simp
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hr hy)

theorem rapid_example {γ : ℝ} (hl : 0 ≤ γ) (hu : γ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
      ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, ∀ ρ : ℝ, 1 ≤ ρ →
        lg ρ ≤ C₁*(lg n)^γ + C₂*lg (lg n) →
        (SufficesAt n n S ρ ∨ DiscountsAt n n S ρ ∨
          AvailabilityAt n n S ρ ∨ ProtocolsAt n n S ρ) →
        (n:ℝ)^((lg n)^(1-γ) / two (A * (lg (lg (4*lg n)))^2)) ≤ S := by
  obtain ⟨A,ha,H⟩ := envsize_one
  have ha' : 0 < A+1 := by positivity
  refine ⟨A+1,ha',?_⟩
  intro C₁ C₂ h₁ h₂
  have hlog : Tendsto (fun n : ℕ => lg n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [H,eventually_ge_atTop (2:ℕ),hlog.eventually (rapid_absorb hl h₁ h₂),
    hlog.eventually (rapid_growth ha' hu)] with n h hn habs hg S ρ hρ hr hmodel
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn'
  have hx : 0 < lg n := zero_lt_one.trans_le (Encoding.log_one (by exact_mod_cast hn))
  have hy : 0 ≤ lg (max n S) := hx.le.trans (log_mono hn₀ (le_max_left _ _))
  have hbound := h n S hn le_rfl ρ hρ (by
    rcases hmodel with hf|hd|ho|hp
    · exact .inl hf
    · exact .inr (.inl hd)
    · exact .inr (.inr ho)
    · exact .inl (protocol_suffices hρ hp))
  let e := (lg n)^(1-γ) / two ((A+1) * (lg (lg (4*lg n)))^2)
  have hsize : (n:ℝ)^e ≤ max (n:ℝ) S := by
    rw [← SAT.real_two hn₀,two_le (hn₀.trans_le (le_max_left _ _))]
    exact rapid_product hx hy (habs ρ hρ hr) hbound
  have hstrict : (n:ℝ) < (n:ℝ)^e :=
    (Real.rpow_one _).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn' hg)
  exact (le_max_iff.mp hsize).resolve_left hstrict.not_ge

end DirectedSteiner.Lower
