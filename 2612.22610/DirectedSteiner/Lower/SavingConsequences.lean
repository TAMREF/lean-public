import DirectedSteiner.Lower.SmallSave

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem saving_growth : Tendsto (fun n : ℕ => lg n) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem saving_loss {A B δ : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, B * two (A * (lg (lg (4*x)))^2) ≤ x^δ := by
  have ht : Tendsto (fun x : ℝ => lg (4*x)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop (4:ℝ),
    ht.eventually (eventually_ge_atTop (4*lg B / δ)),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=2)).bound
      (by positivity : 0 < δ/(4*A)))] with x hx hy h
  have hx' : 0 < x := by linarith only [hx]
  have h4 : lg 4 = 2 := by
    have h2 : two 2 = 4 := by unfold two; rw [Real.rpow_two]; norm_num
    rw [← h2,log_two]
  have he : lg (4*x) = 2 + lg x := by
    rw [← h4]
    exact Real.logb_mul (by norm_num) hx'.ne'
  have hl : 2 ≤ lg x := h4.symm.le.trans (log_mono (by norm_num) hx)
  have hy' : 0 ≤ lg (4*x) := by linarith only [he,hl]
  change ‖(lg (lg (4*x)))^2‖ ≤ δ/(4*A) * ‖lg (4*x)‖ at h
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hy'] at h
  have h1 := (le_div_iff₀ (by positivity : 0 < 4*A)).mp
    (h.trans_eq (div_mul_eq_mul_div _ _ _))
  have h2 := (div_le_iff₀ hd).mp hy
  rw [← two_log hb,← two_add,← SAT.real_two hx']
  apply two_mono.monotone
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (show lg (4*x) ≤ 2*lg x by
    linarith only [he,hl]) hd.le]

private theorem saving_estimate {B δ : ℝ} (hb : 0 < B) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ lg n ∧ ∀ (S : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1/4 →
      (FormAt n S 2 ((1-ε)*2) ∨ CircuitAt n S 2 ((1-ε)*2)) →
      B * (ε * (lg n)^2) ≤ lg (max (n:ℝ) S) * (lg n)^δ := by
  obtain ⟨A,ha,lower⟩ := smallsave_one
  filter_upwards [lower,saving_growth.eventually (eventually_ge_atTop 2),
    saving_growth.eventually (saving_loss ha hb hd)] with n h hn hx
  refine ⟨hn,?_⟩
  intro S ε he he' H
  have hh := h S 2 ε he he' le_rfl (by push_cast; nlinarith only [hn]) (by simpa using H)
  have hl := (div_le_iff₀ (two_pos _)).mp hh
  have hm : 0 ≤ lg (max (n:ℝ) S) := nonneg_of_mul_nonneg_left
    ((show 0 ≤ ε * (lg n)^2 by positivity).trans hl) (two_pos _)
  calc
    _ ≤ B * (lg (max (n:ℝ) S) * two (A * (lg (lg (4*lg n)))^2)) :=
      mul_le_mul_of_nonneg_left hl hb.le
    _ = lg (max (n:ℝ) S) * (B * two (A * (lg (lg (4*lg n)))^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hm

theorem saving_subpower {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ) (h : α + δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      (FormAt n S 2 ((1-(lg n)^(-α))*2) ∨ CircuitAt n S 2 ((1-(lg n)^(-α))*2)) →
      (lg n)^(2-α-δ) ≤ lg S := by
  have ht : Tendsto (fun n : ℕ => lg (lg n)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp saving_growth
  filter_upwards [saving_estimate zero_lt_one hd,ht.eventually (eventually_ge_atTop (2/α))]
    with n hn hl S H
  have hx : 1 < lg n := by linarith only [hn.1]
  have hx' : 0 < lg n := zero_lt_one.trans hx
  have h4 : (4:ℝ) ≤ (lg n)^α := by
    rw [← SAT.real_two hx']
    have h2 : two 2 = 4 := by unfold two; rw [Real.rpow_two]; norm_num
    exact h2.symm.le.trans (two_mono.monotone ((div_le_iff₀' ha).mp hl))
  have he : (lg n)^(-α) ≤ 1/4 := by
    rw [Real.rpow_neg hx'.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hu := hn.2 S _ (by positivity) he H
  rw [one_mul] at hu
  have hmax : (lg n)^(2-α-δ) ≤ lg (max (n:ℝ) S) := by
    rw [Real.rpow_sub hx',div_le_iff₀ (by positivity),sub_eq_add_neg,
      Real.rpow_add hx',Real.rpow_two,mul_comm]
    exact hu
  rcases le_total (n:ℝ) S with hns|hsn
  · rwa [max_eq_right hns] at hmax
  rw [max_eq_left hsn] at hmax
  have hgt := Real.rpow_lt_rpow_of_exponent_lt hx (show 1 < 2-α-δ by linarith only [h])
  rw [Real.rpow_one] at hgt
  exact (hgt.not_ge hmax).elim

theorem saving_polynomial {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, (S:ℝ) ≤ (n:ℝ)^C → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      (FormAt n S 2 ((1-ε)*2) ∨ CircuitAt n S 2 ((1-ε)*2)) →
      ε ≤ (lg n)^(-1+δ) := by
  let B := max C 1
  have hB : 0 < B := hc.trans_le (le_max_left ..)
  filter_upwards [saving_estimate hB hd,eventually_ge_atTop (1:ℕ)] with n hn hn' S hs ε he he' H
  have hx : 0 < lg n := by linarith only [hn.1]
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hmax : max (n:ℝ) S ≤ (n:ℝ)^B := by
    apply max_le
    · exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hn1
        (le_max_right ..))
    exact hs.trans (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left ..))
  have hl : lg (max (n:ℝ) S) ≤ B * lg n := by
    apply (le_two (by exact zero_lt_one.trans_le (hn1.trans (le_max_left ..)))).mp
    rw [SAT.real_two (zero_lt_one.trans_le hn1)]
    exact hmax
  have hineq : ε * (lg n)^2 ≤ lg n * (lg n)^δ := by
    apply (mul_le_mul_iff_right₀ hB).mp
    rw [← mul_assoc B (lg n)]
    exact (hn.2 S ε he he' H).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (lg n)^2)).mp
  apply hineq.trans_eq
  rw [← Real.rpow_two,← Real.rpow_add hx,show -1 + δ + 2 = 1 + δ by ring,
    Real.rpow_add hx,Real.rpow_one]

end DirectedSteiner.Lower
