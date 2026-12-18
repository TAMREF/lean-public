import DirectedSteiner.Lower.CircuitFrontier

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem price_exponent {ν : ℝ} (hν : 0 < ν) {C : ℕ} :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ᶠ a : ℝ in atTop, ∀ p g : ℕ, (p:ℝ) ≤ 12*C*a → g^d ≤ p →
      2*(C:ℝ)*(↑(C*p*g:ℕ):ℝ) ≤ a^(1+ν) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ν)
  have hd' : (0:ℝ) < d := lt_trans (by positivity) hd
  have hsmall : 1/(d:ℝ) < ν := (div_lt_iff₀' hd').mpr ((div_lt_iff₀ hν).mp hd)
  let c := 24*(C:ℝ)^3*(12*(C:ℝ))^(1/(d:ℝ))
  refine ⟨d,Nat.cast_pos.mp hd',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hsmall)).eventually (eventually_ge_atTop c)]
    with a ha h p g hp hg
  have hg' : (g:ℝ) ≤ (p:ℝ)^(1/(d:ℝ)) := by
    have hpow : (g:ℝ)^(d:ℝ) ≤ p := by
      rw [Real.rpow_natCast]
      exact_mod_cast hg
    rw [one_div]
    exact (Real.rpow_rpow_inv (by positivity : (0:ℝ) ≤ g) hd'.ne').symm.trans_le
      (Real.rpow_le_rpow (by positivity) hpow (by positivity))
  have hub : (g:ℝ) ≤ (12*(C:ℝ))^(1/(d:ℝ))*a^(1/(d:ℝ)) := by
    rw [← Real.mul_rpow (by positivity) ha.le]
    exact hg'.trans (Real.rpow_le_rpow (by positivity) hp (by positivity))
  push_cast
  calc
    _ ≤ 2*(C:ℝ)*(C*(12*C*a)*((12*(C:ℝ))^(1/(d:ℝ))*a^(1/(d:ℝ)))) := by gcongr
    _ = c*(a*a^(1/(d:ℝ))) := by unfold c; ring
    _ ≤ a^(ν-1/(d:ℝ))*(a*a^(1/(d:ℝ))) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = a^(1+ν) := by
      rw [Real.rpow_sub ha,Real.rpow_add ha,Real.rpow_one]
      field_simp

private theorem price_ready {a ν : ℝ} {C k L : ℕ} (ha : 0 < a)
    (h : 2*(C:ℝ)*k ≤ a^(1+ν)) (hl : 4*k ≤ L) :
    (1/a^(1+ν) * ((C:ℝ)*L)^(1:ℝ) + 2) * k ≤ (L:ℝ) := by
  have he : 1/a^(1+ν)*(C:ℝ)*k ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h]
  have hl' : 4*(k:ℝ) ≤ L := by exact_mod_cast hl
  rw [Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) L),hl']

private theorem hard_at {a ν : ℝ} {C p g L : ℕ} (ha : 0 < a) (hc : 0 < C) (hg : 0 < g)
    (hL : 0 < L) (hprice : (1/a^(1+ν) * ((C:ℝ)*L)^(1:ℝ) + 2) * (C*p*g:ℕ) ≤ (L:ℝ))
    (hsize : (C:ℝ)*a < p) (H : BothInputs (1/4) p g L C) :
    HardAt L C (fun n => (n:ℝ)^(1/a^(1+ν))) (fun n => (n:ℝ)^a) := by
  obtain ⟨X,T,fx,ft,G,K,O,hn,hu,hdeg,hsp,hK,hO,hspan,hpriceG,havail⟩ := H
  let : Fintype X := fx
  let : Fintype T := ft
  let n := Fintype.card X
  have hp : 0 < p := Nat.cast_pos.mp (lt_trans (by positivity) hsize)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity : 0 < 2^L) hn)
  obtain ⟨t,ht,htN,hgap⟩ := log_price zero_le_one (by positivity) hL hn hu hprice
  have ht' : 2^t ≤ n := (Nat.le_self_pow (show C*p*g ≠ 0 by positivity) _).trans htN
  obtain ⟨hform,hdisc⟩ := hpriceG (2^t) ht htN
  have horder (r : ℕ) (hr : n^p ≤ r^C) : (n:ℝ)^a < r := by
    have h := log_order (η:=0) le_rfl ha hL hc hn hu (by rwa [Real.rpow_zero,mul_one]) hr
    rw [add_zero,Real.rpow_one,SAT.real_two hn'] at h
    exact h
  refine ⟨X,T,fx,ft,G,O,K,t,hn,hu,ht,ht',hdeg,hsp,hO,hspan,hK,?_⟩
  intro ρ hr hρ
  rw [Real.rpow_one,SAT.real_two hn'] at hgap
  have hρ' : ρ ≤ (1-1/4:ℝ)*↑(2^t:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    change ρ ≤ (n:ℝ)^(1/a^(1+ν)) at hρ
    linarith only [hρ,hgap,pow_nonneg (by norm_num : (0:ℝ) ≤ 2) t]
  constructor
  · intro r E _ _ _ h
    apply horder
    exact hform r E (.inl (relax_factor (by positivity) (by linarith) hρ'
      (h.elim id diagonal_lift)))
  · intro W _ D h
    apply horder
    rcases h with h|h
    · apply hdisc W D
      intro x
      refine ⟨(h x).1,fun hgap' => (h x).2 ?_⟩
      intro A ha' hs
      exact (mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg K)).trans_lt (hgap' A ha' hs)
    · apply havail ρ hr _ W D h
      have ht₀ : ρ ≤ ↑(2^t:ℕ) :=
        hρ'.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
      exact (pow_le_pow_left₀ (zero_le_one.trans hr) ht₀ _).trans (by exact_mod_cast htN)

theorem polynomial_circuit {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ a : ℝ in atTop, ∀ᶠ L : ℕ in atTop,
      HardAt L C (fun n => (n:ℝ)^(1/a^(1+ν))) (fun n => (n:ℝ)^a) := by
  obtain ⟨A,C,hA,hC,graphs⟩ := simultaneous_models (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  obtain ⟨d,hd,pay⟩ := price_exponent (C:=C) hν
  have ht : Tendsto (fun a : ℝ => ⌈(C:ℝ)*a⌉₊) atTop atTop :=
    (tendsto_nat_ceil_atTop (α:=ℝ)).comp (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < C))
  have ht' : Tendsto (fun a : ℝ => 6*⌈(C:ℝ)*a⌉₊) atTop atTop :=
    tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_left _ (by decide : 0 < 6)) ht
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),pay,ht.eventually graphs,
    ht'.eventually (stage_small A hA hd)] with a ha hpay hgraph hg
  let q := ⌈(C:ℝ)*a⌉₊
  let p := 6*q
  let g := stageLoss A p
  have hg' : 0 < g := Nat.ceil_pos.mpr (two_pos _)
  have hc : 1 ≤ (C:ℝ) := by exact_mod_cast hC
  have hca : 1 ≤ (C:ℝ)*a := one_le_mul_of_one_le_of_one_le hc ha
  have hp : (p:ℝ) ≤ 12*C*a := by
    have hq : (q:ℝ) ≤ 2*((C:ℝ)*a) := Tradeoff.round_up hca
    unfold p
    push_cast
    linarith only [hq]
  have hsize : (C:ℝ)*a < p := by
    have hq : (C:ℝ)*a ≤ q := Nat.le_ceil _
    unfold p
    push_cast
    linarith only [hq,hca]
  have hbound := hpay p g hp hg
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop (4*(C*p*g)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop
      ((C:ℝ)*p*g*lg p))] with L hL hl hfit
  have ha' : 0 < a := zero_lt_one.trans_le ha
  exact hard_at ha' hC hg' hL (price_ready ha' hbound hl) hsize (hgraph L hfit).1

end DirectedSteiner.Lower
