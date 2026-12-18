import DirectedSteiner.Lower.PairLimits
import DirectedSteiner.Lower.WideSystem

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem sq_log_large :
    Tendsto (fun n : ℕ => lg n) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem from_log {x : ℝ} {S : ℕ} (hx : 0 < x) (h : x ≤ lg S) :
    two x ≤ (S : ℝ) := by
  have hs : 0 < S := by
    by_contra! hn
    simp [show S = 0 by omega,lg] at h
    exact hx.not_ge h
  exact (two_le (by positivity)).mpr h

private theorem fit_power {p h L w n : ℕ} (hn : 0 < n) (hp : p+1 ≤ 2^h)
    (hx : (↑((h+L*w)*60:ℕ):ℝ) ≤ lg n) : ((p+1)*(2^L)^w)^60 ≤ n := by
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp) 60).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  have h := (two_le (by positivity : 0 < (n:ℝ))).mpr hx
  rw [two_nat] at h
  exact_mod_cast h

private theorem room {m : ℕ} (hm : 64 ≤ m) : 4294967296*m ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private theorem wide_fit {m : ℕ} (hm : 64 ≤ m) :
    4*(2^(4000*m)*(4*(4000*m)))*(128*2^m)^16384 ≤ (2^(2*m))^16384 := by
  have hsmall : 4*(4*(4000*m)) ≤ 2^(4000*m) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 4000*m))
    have := room hm
    omega
  have hpb : 4*(2^(4000*m)*(4*(4000*m))) ≤ (2:ℕ)^(4000*m+4000*m) := by
    rw [pow_add,mul_left_comm 4]
    exact Nat.mul_le_mul_left _ hsmall
  apply (Nat.mul_le_mul_right _ hpb).trans
  rw [show 128 = (2:ℕ)^7 by decide,← pow_add,← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem wide_params {m : ℕ} (hm : 64 ≤ m) :
    ∃ B : Blocks (Models.Parity.Wide.Var 16384 (2^(2*m))) (2^(4000*m)) (2^m),
      (∀ i, (B.vars i).card ≤ 4*16384*(4*(4000*m))) ∧
      ∀ x, 2^(4000*m) < B.count x + 4*16384*2^(2*m) := by
  have hk : 2*2^m ≤ (2:ℕ)^(2*m) := by
    rw [mul_comm 2 (2^m),← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : 8*16384*(4*(4000*m)) ≤ (2:ℕ)^m := by
    have := room hm
    omega
  have ht : 4*16384*2^(2*m) ≤ (2:ℕ)^(4000*m) := by
    rw [show 4*16384 = (2:ℕ)^16 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : 4*16384*2^(2*m) + (4000*m)*(4*16384*2^(2*m)) <
      4*16384*2^(2*m)*(4*(4000*m)) := by
    rw [mul_comm (4000*m),← mul_one (4*16384*2^(2*m))]
    nlinarith [show 0 < (2:ℕ)^(2*m) by positivity]
  exact Models.Parity.Wide.wide_system (by decide) (by positivity) hk (by positivity)
    (wide_fit hm) hs ht le_rfl hr

private theorem wide_margin {m : ℕ} {y : ℝ} (hm : 64 ≤ m) (hy : y ≤ m) :
    (↑(4*16384*2^(2*m):ℕ):ℝ) + 4 ≤ two (-y) * ↑(2^(4000*m):ℕ) := by
  have h : 4*16384*2^(2*m)+4 ≤ (2:ℕ)^(4000*m-m) := by
    have he : 4*16384*2^(2*m) = (2:ℕ)^(16+2*m) := by rw [pow_add]; rfl
    rw [he]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16+2*m+1 ≤ 4000*m-m))
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n:=16+2*m)
    omega
  have h' : (↑(4*16384*2^(2*m):ℕ):ℝ) + 4 ≤ two (↑(4000*m-m:ℕ)) := by
    rw [two_nat]
    exact_mod_cast h
  apply h'.trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat,← two_add]
  apply two_mono.monotone
  rw [Nat.cast_sub (by omega : m ≤ 4000*m)]
  linarith

private theorem wide_size {m n : ℕ} (hn : 0 < n) (hm : 64 ≤ m)
    (hy : (m:ℝ) ≤ 2*((1/100000000)*Real.sqrt (lg n))) :
    ((2^(4000*m)+1)*(2^(4000*m))^(4*16384*(4*(4000*m))))^60 ≤ n := by
  have hp : 2^(4000*m)+1 ≤ (2:ℕ)^(4000*m+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n:=4000*m)
    omega
  apply fit_power hn hp
  have hlog : 0 ≤ lg n := by
    apply (two_le (by positivity : 0 < (n:ℝ))).mp
    rw [two_zero]
    exact_mod_cast hn
  have hs := pow_le_pow_left₀ (by positivity) hy 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hlog] at hs
  have hm' : 64 ≤ (m:ℝ) := by exact_mod_cast hm
  push_cast
  nlinarith [show 0 ≤ (m:ℝ)*((m:ℝ)-1) by exact mul_nonneg (by positivity) (by linarith)]

private theorem constant_threshold {η : ℝ} {q b : ℕ} (hu : η < 1)
    (hb : 10 < η*b) (hq : 0 < q) (hlarge : 4 ≤ η*q) :
    ∃ t : ℕ, t ≤ 6*q ∧ 9*q < t*b ∧ (t:ℝ) + 4 ≤ η * ↑(6*q:ℕ) := by
  let t := ⌊2*η*q⌋₊
  have hlo : 2*η*q < (t:ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (t:ℝ) ≤ 2*η*q := Nat.floor_le (by linarith)
  refine ⟨t,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith [mul_lt_mul_of_pos_right hu (show (0:ℝ) < q by positivity)]
  · apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    have hq' : (0:ℝ) < q := by positivity
    have ht : η*q ≤ (t:ℝ) := by linarith only [hlarge,hlo]
    linarith only [hq',mul_lt_mul_of_pos_right hb hq',
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) b)]
  · push_cast
    linarith only [hhi,hlarge]

private theorem constant_size {m n b : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hy : (m:ℝ) ≤ 2*((1/(2*60*(4+4000*(3*(b:ℝ)))))*lg n)) :
    ((6*2^m+1)*(2^(4000*m))^(3*b))^60 ≤ n := by
  have hp : 6*2^m+1 ≤ (2:ℕ)^(4*m) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3+m ≤ 4*m))
    rw [pow_add]
    have := Nat.lt_two_pow_self (n:=m)
    omega
  apply fit_power hn hp
  push_cast
  field_simp at hy
  linarith only [hy]

private theorem constant_scale {η : ℝ} {b m n S : ℕ} (hu : η < 1) (hb : 0 < b)
    (hwin : 10 < η*b) (hm : 2 ≤ m) (hm' : 2*Models.Parity.Sparse.scale b ≤ m)
    (hq : Models.Parity.Sparse.scale b * (16*b) ≤ 2^m)
    (hlarge : 4 ≤ η*↑(2^m:ℕ))
    (hn : ((6*2^m+1)*(2^(4000*m))^(3*b))^60 ≤ n)
    (H : CircuitAt n S 2 (2-η)) : (↑(2^m:ℕ):ℝ) ≤ lg S := by
  let q := (2:ℕ)^m
  obtain ⟨t,ht,ht',hmargin⟩ := constant_threshold hu hwin (by positivity : 0 < q) hlarge
  obtain ⟨hd,hd',hlin,_,_,B,_,_,hw,_,_,_,hs,_⟩ :=
    Models.Parity.Sparse.regular_system hb hq ht ht'
  have hv : Fintype.card (Models.Parity.Sparse.Var q) ≤ 2^(4000*m/1000) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2+m ≤ 4000*m/1000))
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  let d := 4*(q / Models.Parity.Sparse.scale b / 8)
  have hr : (↑(4000*m:ℕ):ℝ)*d / 2000 ≤ lg S :=
    pair_limits B (by positivity) ((show 2 ≤ 6*b by omega).trans hd)
      (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact hd')
      (by omega) hv (fun x => (hs x).le) hu hmargin hw hn (Or.inr H)
  have hq' : q ≤ 2*m*d := hlin.trans (Nat.mul_le_mul_right _ (by omega))
  apply le_trans _ hr
  push_cast
  have h : (q:ℝ) ≤ 2*m*d := by exact_mod_cast hq'
  unfold q at h
  push_cast at h
  linarith only [h]

theorem singleton_vanishing :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      let y := c * Real.sqrt (lg n)
      CircuitAt n S 2 (2 - two (-y)) → two (two y) ≤ (S:ℝ) := by
  let c : ℝ := 1/100000000
  have hc : 0 < c := by unfold c; positivity
  have htop : Tendsto (fun n : ℕ => c * Real.sqrt (lg n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp sq_log_large).const_mul_atTop hc
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),htop.eventually (eventually_ge_atTop 64)]
    with n hn hy
  intro S y H
  let m := ⌈y⌉₊
  have hy' : (64:ℝ) ≤ y := hy
  have hym : y ≤ (m:ℝ) := Nat.le_ceil y
  have hm : 64 ≤ m := by exact_mod_cast hy'.trans hym
  have hm' : (m:ℝ) ≤ 2*y := by
    linarith only [hy',Nat.ceil_lt_add_one (show 0 ≤ y by linarith)]
  have hη : two (-y) < 1 := by
    rw [← two_zero]
    exact two_mono (by linarith only [hy'])
  have hu : 2^m ≤ Fintype.card (Models.Parity.Wide.Var 16384 (2^(2*m))) := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 2*m)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hv : Fintype.card (Models.Parity.Wide.Var 16384 (2^(2*m))) ≤ 2^(4000*m/1000) := by
    rw [Fintype.card_fin,show 4*16384 = (2:ℕ)^16 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨B,hw,hs⟩ := wide_params hm
  have hd : 2 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m)
  have h := pair_limits B (by positivity) hd hu (by omega) hv (fun x => (hs x).le)
    hη (wide_margin hm hym) hw (wide_size hn hm hm') (Or.inr H)
  apply from_log (two_pos _)
  apply (two_mono.monotone hym).trans
  rw [two_nat]
  apply le_trans _ h
  push_cast
  have hr : 1 ≤ (m:ℝ) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2^m),
    show (0:ℝ) ≤ 2^m by positivity]

theorem singleton_constant {η : ℝ} (hη : 0 < η) (hu : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      CircuitAt n S 2 (2-η) → two ((n:ℝ)^c) ≤ (S:ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (10/η)
  have hb' : 0 < b := Nat.cast_pos.mp (lt_trans (by positivity) hb)
  have hwin : 10 < η*b := (div_lt_iff₀' hη).mp hb
  let c : ℝ := 1/(2*60*(4+4000*(3*(b:ℝ))))
  have hc : 0 < c := by unfold c; positivity
  have htop : Tendsto (fun n : ℕ => c * lg n) atTop atTop :=
    sq_log_large.const_mul_atTop hc
  have hceil : Tendsto (fun n : ℕ => ⌈c * lg n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp htop
  have hpow : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlarge : Tendsto (fun n : ℕ => η * ↑(2^⌈c * lg n⌉₊:ℕ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (hpow.comp hceil)).const_mul_atTop hη
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),htop.eventually (eventually_ge_atTop 2),
    hceil.eventually (eventually_ge_atTop (2*Models.Parity.Sparse.scale b)),
    (hpow.comp hceil).eventually (eventually_ge_atTop (Models.Parity.Sparse.scale b*(16*b))),
    hlarge.eventually (eventually_ge_atTop 4)] with n hn hy hsc hq hl
  intro S H
  let m := ⌈c * lg n⌉₊
  have hym : c * lg n ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 2 ≤ m := by exact_mod_cast hy.trans hym
  have hm' : (m:ℝ) ≤ 2*(c*lg n) := by
    linarith only [hy,Nat.ceil_lt_add_one (show 0 ≤ c * lg n by linarith)]
  have h := constant_scale hu hb' hwin hm hsc hq hl (constant_size hn (by omega) hm') H
  apply from_log (by positivity)
  have hn' : (0:ℝ) < n := by positivity
  have he : (n:ℝ)^c = two (c * lg n) := by
    rw [mul_comm c, two, Real.rpow_mul (by norm_num)]
    exact congrArg (· ^ c) (two_log hn').symm
  rw [he]
  apply (two_mono.monotone hym).trans
  rw [two_nat]
  exact_mod_cast h

end DirectedSteiner.Lower
