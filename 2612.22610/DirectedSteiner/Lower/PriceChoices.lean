import DirectedSteiner.Lower.UniformChoices
import DirectedSteiner.Lower.ThresholdWindow

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP
open Filter Tradeoff.Target
variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem guarantee_mono {k n : ℕ} (j : ℕ) (h : k ≤ n) :
    guaranteeAt k j ≤ guaranteeAt n j :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr h) (by positivity)) (by positivity)

private theorem fourth_choice {n : ℕ} (hn : 0 < (n:ℝ)) (hx : 0 < lg n)
    (hy : 8 ≤ lg (lg n)) (h : lg (lg n) ≤ lg n) :
    ∃ l : ℕ, 1 ≤ l ∧ (l:ℝ) ≤ 8 * lg n / lg (lg n) ∧ guaranteeAt n l < (lg n)^4 := by
  let x := lg n
  let y := lg x
  change 0 < x at hx
  change 8 ≤ y at hy
  change y ≤ x at h
  have hp : 0 < y := by linarith only [hy]
  let l := ⌈4*x/y⌉₊
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hceil : 4*x/y ≤ l := Nat.le_ceil _
  have hcap : (l:ℝ) ≤ 8*x/y := by
    have h1 : 1 ≤ 4*x/y := (one_le_div hp).mpr (by linarith only [h,hx])
    exact (Tradeoff.round_up h1).trans_eq (by ring)
  have hlx : (l:ℝ) ≤ x := hcap.trans ((div_le_iff₀ hp).mpr (by nlinarith only [hx,hy]))
  have hexp : (l:ℝ)⁻¹ * lg n ≤ y/4 := by
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < (l:ℝ))]
    change x ≤ _
    linarith only [(div_le_iff₀ hp).mp hceil]
  have hprice : 25 * (n:ℝ)^((l:ℝ)⁻¹) < x := by
    rw [← SAT.real_two hn]
    have h25 : 25 < two 5 := by
      rw [show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,two_nat]
      norm_num
    calc
      _ < two 5 * two ((l:ℝ)⁻¹ * lg n) := mul_lt_mul_of_pos_right h25 (two_pos _)
      _ = two (5 + (l:ℝ)⁻¹ * lg n) := (two_add ..).symm
      _ ≤ two y := two_mono.monotone (by linarith only [hexp,hy])
      _ = x := two_log hx
  refine ⟨l,hl,hcap,?_⟩
  calc
    _ = (l:ℝ)^3 * (25 * (n:ℝ)^((l:ℝ)⁻¹)) := by unfold guaranteeAt; ring
    _ < (l:ℝ)^3 * x := mul_lt_mul_of_pos_left hprice (by positivity)
    _ ≤ x^3 * x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlx 3) hx.le
    _ = _ := (pow_succ x 3).symm

theorem price_choices {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ j l : ℕ,
      1 ≤ j ∧ (j:ℝ) ≤ C * (lg n)^(1-γ) ∧ 1 ≤ l ∧
      (l:ℝ) ≤ C * lg n / lg (lg n) ∧
      (∀ k, k ≤ n → guaranteeAt k j < powerPrice γ n) ∧
      (∀ k, k ≤ n → guaranteeAt k l < fourthPrice n) := by
  obtain ⟨D,hD,hpow⟩ := uniform_power hg hu (by norm_num : (0:ℝ) < 1/2)
  have ht : Tendsto (fun n : ℕ => lg n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => lg (lg n)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp ht
  have hs := (Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=1)).bound
    (by norm_num : (0:ℝ) < 1)
  refine ⟨max D 8,hD.trans_le (le_max_left ..),?_⟩
  filter_upwards [hpow,eventually_gt_atTop (0:ℕ),ht.eventually (eventually_gt_atTop 0),
    ht'.eventually (eventually_ge_atTop 8),ht.eventually hs] with n hp hn hx hy he
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hy' : 0 < lg (lg n) := by linarith only [hy]
  change ‖(lg (lg n))^1‖ ≤ 1 * ‖lg n‖ at he
  rw [pow_one,Real.norm_of_nonneg hy'.le,one_mul,Real.norm_of_nonneg hx.le] at he
  obtain ⟨j,hj,hsize,_,hcost⟩ := hp
  obtain ⟨l,hl,hsize',hcost'⟩ := fourth_choice hn' hx hy he
  have hc : lg n ≤ (Nat.clog 2 n : ℝ) := by
    apply (le_two hn').mp
    rw [two_nat]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  refine ⟨j,l,hj,hsize.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),
    hl,hsize'.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hx.le) hy'.le),?_,?_⟩
  · intro k hk
    apply ((guarantee_mono j hk).trans hcost).trans_lt
    rw [powerPrice,Nat.cast_pow,Nat.cast_ofNat,← two_nat]
    apply two_mono
    have hpos : 0 < (lg n)^γ := by positivity
    exact (show 1/2 * (lg n)^γ < (lg n)^γ by linarith only [hpos]).trans_le
      ((Real.rpow_le_rpow hx.le hc hg.le).trans (Nat.le_ceil _))
  · intro k hk
    apply ((guarantee_mono l hk).trans_lt hcost').trans_le
    rw [fourthPrice,Nat.cast_pow]
    exact pow_le_pow_left₀ hx.le hc _

end DirectedSteiner.Rounding.FiniteLP
