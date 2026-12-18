import DirectedSteiner.Rounding.Linear
import DirectedSteiner.Lower.EnvelopeOne

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP
open Filter
variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def guaranteeAt (k j : ℕ) := 25 * (j:ℝ)^3 * (k:ℝ)^((j:ℝ)⁻¹)

private theorem eventual_logs {γ D : ℝ} (hg : 0 < γ) (hd : 0 < D) :
    ∀ᶠ k : ℕ in atTop, 0 < (k:ℝ) ∧ 100 ≤ lg k ∧
      lg (2*k) = 1 + lg k ∧ 1 ≤ lg (lg (2*k)) ∧ lg (lg (2*k)) ≤ 2 * lg (lg k) ∧
      D * lg (lg k) ≤ (lg k)^γ := by
  have ht : Tendsto (fun k : ℕ => lg k) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have htwo := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have small := (isLittleO_log_rpow_atTop hg).bound (div_pos htwo hd)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 100),
    ht.eventually small] with k hk hx hs
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have he : lg (2*k) = 1 + lg k := by
    have h2 : lg 2 = 1 := by simpa only [two_one] using log_two 1
    exact (Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) hk'.ne').trans (congrArg (· + lg k) h2)
  let x := lg k
  change 100 ≤ x at hx
  have hx' : 0 < x := by linarith only [hx]
  refine ⟨hk',hx,he,Encoding.log_one (by rw [he]; change 2 ≤ 1+x; linarith only [hx]),?_,?_⟩
  · rw [he]
    calc
      _ ≤ lg (x^2) := log_mono (add_pos one_pos hx') (by change 1+x ≤ x^2; nlinarith only [hx])
      _ = _ := by rw [lg,Real.logb_pow]; norm_num [lg,x]
  · change ‖Real.log x‖ ≤ Real.log 2 / D * ‖x ^ γ‖ at hs
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith only [hx] : 1 ≤ x)),
      Real.norm_of_nonneg (by positivity : 0 ≤ x^γ)] at hs
    change D * (Real.log x / Real.log 2) ≤ x^γ
    rw [← mul_div_assoc,div_le_iff₀ htwo,mul_comm, mul_comm (x^γ)]
    rw [div_mul_eq_mul_div] at hs
    exact (le_div_iff₀ hd).mp hs

private theorem guarantee_bound {k j : ℕ} {a : ℝ} (hk : 0 < (k:ℝ))
    (h : lg k / j ≤ a) :
    guaranteeAt k j ≤ 25 * (j:ℝ)^3 * two a := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 25 * (j:ℝ)^3)
  have he : (k:ℝ)^((j:ℝ)⁻¹) = two (lg k / j) := by
    rw [div_eq_mul_inv,two,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact congrArg (fun r : ℝ => r ^ ((j:ℝ)⁻¹)) (two_log hk).symm
  exact he.trans_le (two_mono.monotone h)

theorem uniform_power {γ c : ℝ} (hg : 0 < γ) (hu : γ < 1) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ j : ℕ,
      1 ≤ j ∧ (j:ℝ) ≤ C * (lg k)^(1-γ) ∧ (j:ℝ) ≤ lg k / lg (lg (2*k)) ∧
      guaranteeAt k j ≤ two (c * (lg k)^γ) := by
  let C := 2/c + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventual_logs hg (by positivity : 0 < 2*C + 8/c)]
    with k h
  obtain ⟨hk,hx,_,hy,hy',hs⟩ := h
  let x := lg k
  let y := lg (lg (2*k))
  change 100 ≤ x at hx
  change 1 ≤ y at hy
  change y ≤ 2 * lg x at hy'
  change (2*C + 8/c) * lg x ≤ x^γ at hs
  have hxl := Encoding.log_one (by linarith only [hx] : 2 ≤ x)
  have hx' : 0 < x := by linarith only [hx]
  have hy₀ : 0 < y := by linarith only [hy]
  have hsplit : x^(1-γ) * x^γ = x := by
    rw [← Real.rpow_add hx',sub_add_cancel,Real.rpow_one]
  let j := ⌈(2/c) * x^(1-γ)⌉₊
  have hj : (2/c) * x^(1-γ) ≤ j := Nat.le_ceil _
  have hpos : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have hj' : (j:ℝ) ≤ C * x^(1-γ) := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2/c) * x^(1-γ))).le.trans
    rw [show C = 2/c + 1 from rfl,add_mul,one_mul]
    exact add_le_add le_rfl (Real.one_le_rpow (by linarith only [hx]) (by linarith only [hu]))
  have hcy : C * y ≤ x^γ := by
    have hh := mul_le_mul_of_nonneg_left hy' hC.le
    linarith only [hh,hs,show 0 ≤ 8/c * lg x by positivity]
  have hcap : (j:ℝ) ≤ x/y := by
    apply hj'.trans
    rw [le_div_iff₀ hy₀]
    calc
      _ = x^(1-γ) * (C*y) := by ring
      _ ≤ x^(1-γ) * x^γ := mul_le_mul_of_nonneg_left hcy (by positivity)
      _ = x := hsplit
  have hjx := hcap.trans (div_le_self hx'.le hy)
  refine ⟨j,hpos,hj',hcap,?_⟩
  have hexp : x / j ≤ c * x^γ / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (j:ℝ))]
    calc
      x = c * x^γ / 2 * (2/c * x^(1-γ)) := by
        conv_lhs => rw [← hsplit]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (by positivity)
  have hpoly : 25 * (j:ℝ)^3 ≤ two (c*x^γ / 2) := by
    have hsmall : 8 / c * lg x ≤ x^γ := by
      linarith only [hs,show 0 ≤ 2*C * lg x by positivity]
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hsmall
    calc
      _ ≤ x * x^3 := mul_le_mul (by linarith only [hx])
        (pow_le_pow_left₀ (by positivity) hjx 3) (by positivity) hx'.le
      _ = two (lg x * (↑(4:ℕ):ℝ)) := by rw [← two_pow,two_log hx']; ring
      _ ≤ _ := two_mono.monotone (by push_cast; linarith only [hsmall])
  apply (guarantee_bound hk hexp).trans
  apply (mul_le_mul_of_nonneg_right hpoly (two_nonneg _)).trans_eq
  rw [← two_add,add_halves]


theorem uniform_polylog :
    ∀ᶠ k : ℕ in atTop, ∃ j : ℕ,
      1 ≤ j ∧ (j:ℝ) ≤ lg k / lg (lg (2*k)) ∧ guaranteeAt k j ≤ (lg k)^6 := by
  filter_upwards [eventual_logs (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2)]
    with k h
  obtain ⟨hk,hx,he,hy,hy',hs⟩ := h
  rw [Real.rpow_one] at hs
  let x := lg k
  let y := lg (lg (2*k))
  change 100 ≤ x at hx
  change 1 ≤ y at hy
  have hx' : 0 < x := by linarith only [hx]
  have hy₀ : 0 < y := by linarith only [hy]
  let j := ⌊x/y⌋₊
  have hj : 0 < j := Nat.floor_pos.mpr ((one_le_div hy₀).mpr (hy'.trans hs))
  have hcap : (j:ℝ) ≤ x/y := Nat.floor_le (by positivity)
  have hjx := hcap.trans (div_le_self hx'.le hy)
  have hlow : x/y ≤ 2*j := by
    have h : x/y < (j:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,show (1:ℝ) ≤ j by exact_mod_cast hj]
  have hexp : x / j ≤ 2*y := by
    rw [div_le_iff₀ (by positivity : 0 < (j:ℝ))]
    linarith only [(div_le_iff₀ hy₀).mp hlow]
  have htwo : two (2*y) ≤ (2*x)^2 := by
    rw [show 2*y = y * (↑(2:ℕ):ℝ) by norm_num; ring,← two_pow]
    unfold y
    rw [he,two_log (by positivity : 0 < 1 + lg k)]
    exact pow_le_pow_left₀ (add_pos one_pos hx').le (by change 1+x ≤ 2*x; linarith only [hx]) _
  refine ⟨j,hj,hcap,(guarantee_bound hk hexp).trans ?_⟩
  calc
    _ ≤ 25 * x^3 * (2*x)^2 := by gcongr; exact two_nonneg _
    _ = 100 * x^5 := by ring
    _ ≤ x*x^5 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by change _ = x^6; ring

end DirectedSteiner.Rounding.FiniteLP
