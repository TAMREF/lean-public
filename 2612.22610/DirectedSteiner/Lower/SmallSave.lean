import DirectedSteiner.Lower.SavingParameters
import DirectedSteiner.Lower.HighAccuracy
import DirectedSteiner.Lower.SavingClaims

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

theorem smallsave_one : SavingBound (fun x => (lg (lg (4*x)))^2) := by
  obtain ⟨D,s₁,hD,setup⟩ := Decoding.Fast.supply
  obtain ⟨C,hC,ready⟩ := saving_parameters hD s₁
  refine ⟨C,hC,?_⟩
  filter_upwards [ready,eventually_ge_atTop (2 : ℕ)] with n fit hn S Γ ε he he' hg hg' H
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hmax := log_mono (by linarith : (0:ℝ) < n)
    (le_max_left _ (S:ℝ))
  rcases fit Γ ε he he' hg hg' with small|⟨p,b,a,q,k,t,l,U,
    ha,hq,hk,hk',hfit,hwidth,ht,hl,hr,hp,hku,hi,hv,ht',hm,hΓ,
    hrank,hU,hslots,hsize,hgoal⟩
  · exact small.trans hmax
  obtain ⟨B,hvars,hcount⟩ := Models.Parity.Wide.wide_system ha hq hk (by omega) hfit hwidth ht hl hr
  have hcount' (x) : (1-ε/2)*(p:ℝ) ≤ B.count x := by
    have h : (p:ℝ) < (B.count x:ℝ) + t := by exact_mod_cast hcount x
    linarith only [h,ht']
  obtain ⟨P⟩ := setup _ hslots U hU
  have hcard : Fintype.card (Models.Parity.Wide.Var a q) = 4*a*q := Fintype.card_fin _
  rw [← hcard] at hku hi hv hrank
  apply hgoal.trans
  apply (high_accuracy B hp hk' hku hi hv hvars hcount' he he' hm hg hΓ hrank hU P hsize H).trans
  rcases Nat.eq_zero_or_pos S with rfl|hs
  · simp only [Nat.cast_zero,lg,Real.logb_zero]
    exact zero_le_one.trans ((Encoding.log_one hn').trans hmax)
  exact log_mono (Nat.cast_pos.mpr hs) (le_max_right _ _)

theorem smallsave_zero : SavingBound (fun x => SAT.shape (lg (4*x))) := by
  obtain ⟨A,hA,lower⟩ := smallsave_one
  unfold SavingBound
  have ht : Tendsto (fun n : ℕ => lg (4*lg n)) atTop atTop := by
    have hlog := Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
    exact hlog.comp ((hlog.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 4))
  refine ⟨A,hA,?_⟩
  filter_upwards [lower,ht.eventually (eventually_ge_atTop (2:ℝ)),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=3)).bound
      (by norm_num : (0:ℝ) < 1))] with n h ht' hc S Γ ε he he' hg hg' H
  apply le_trans _ (h S Γ ε he he' hg hg' H)
  apply div_le_div_of_nonneg_left (by positivity) (two_pos _)
  apply two_mono.monotone
  apply mul_le_mul_of_nonneg_left _ hA.le
  let x := lg (4*lg n)
  have hx : 2 ≤ x := ht'
  have hy : 1 ≤ lg x := Encoding.log_one hx
  have hxy : lg x ≤ x^((2:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [SAT.shape_cube (by linarith)]
    change ‖(lg x)^3‖ ≤ 1 * ‖x‖ at hc
    rw [Real.norm_of_nonneg (by positivity),one_mul,Real.norm_of_nonneg (by positivity)] at hc
    exact hc.trans (by nlinarith)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hxy (by linarith)

end DirectedSteiner.Lower
