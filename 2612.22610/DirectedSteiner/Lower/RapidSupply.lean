import DirectedSteiner.Decoding.FastSupply
import DirectedSteiner.Lower.Simultaneous

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Tradeoff Fixed.Binary.Design Decoding.Fast

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 18000000
set_option maxRecDepth 9000

def rapidLoss (A : ℝ) (p : ℕ) := ⌈two (A * (lg (lg (4*(p:ℝ))))^2)⌉₊

private theorem rapid_fit_log {r d l : ℕ} (hr : 1 ≤ r) (hl : 0 < l)
    (hd : d ≤ (2^r)^6) (hlu : l ≤ (2^r)^11) :
    let M := (2^l)^d*l
    (lg (lg (4*(M:ℝ))))^2 ≤ (20*(r:ℝ))^2 := by
  intro M
  let t := (2:ℕ)^r
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have ht' : 0 < t := by omega
  have he : 2 + d*l + l ≤ t^20 := by
    have h1 : d*l ≤ t^17 := (Nat.mul_le_mul hd hlu).trans_eq (pow_add t 6 11).symm
    have h2 : l ≤ t^17 := hlu.trans (Nat.pow_le_pow_right ht' (by decide : 11 ≤ 17))
    have h3 : t^17 ≤ t^20 := Nat.pow_le_pow_right ht' (by decide)
    have h4 : 8*t^17 ≤ t^20 :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 3)).trans_eq (pow_add t 3 17).symm
    omega
  have hM : 4*M ≤ 2^(t^20) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide) he)
    unfold M
    rw [← mul_assoc, ← pow_mul, mul_comm l d, pow_add, pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have hM' : 4 ≤ 4*(M:ℝ) := by
    have : 0 < M := by unfold M; positivity
    exact_mod_cast Nat.le_mul_of_pos_right 4 this
  have hlow : 2 ≤ lg (4*(M:ℝ)) := by
    apply (two_le (by positivity)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith only [hM']
  have hhi : lg (4*(M:ℝ)) ≤ (t^20:ℕ) := by
    apply (le_two (by positivity)).mp
    rw [two_nat]
    exact_mod_cast hM
  apply pow_le_pow_left₀ (zero_le_one.trans (Encoding.log_one hlow))
  apply (le_two (by positivity)).mp
  apply hhi.trans_eq
  rw [show 20*(r:ℝ) = (r:ℝ)*↑(20:ℕ) by push_cast; ring,← two_pow,two_nat]
  unfold t
  push_cast
  rfl

private theorem rapid_fit_loss {u d l μ z : ℝ} (h : 2 ≤ u)
    (hl : 0 ≤ l) (hm : 0 ≤ μ) (hd' : d ≤ u^6)
    (hm' : μ ≤ u^10) (hl' : l ≤ u^11) (hz : z ≤ u) :
    2 + d*l + μ*l + z*(μ*l*(8*l)) ≤ u^50 := by
  have hu : 1 ≤ u := by linarith
  calc
    _ ≤ 2 + u^6*u^11 + u^10*u^11 + u*(u^10*u^11*(8*u^11)) := by gcongr
    _ ≤ 12*u^33 := by
      linarith only [one_le_pow₀ (n:=33) hu, pow_le_pow_right₀ hu (by decide : 17 ≤ (33:ℕ)),
        pow_le_pow_right₀ hu (by decide : 21 ≤ (33:ℕ))]
    _ ≤ u^4*u^33 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (by norm_num : (12:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) h _)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hu (by decide)

private theorem rapid_entry_card (V T : Type) [Fintype V] [Fintype T] [DecidableEq V] :
    Fintype.card (Fixed.Binary.Entry V T) ≤ 2^(1+Fintype.card V+Fintype.card T) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_fun,ZMod.card,pow_add,pow_add,pow_one,mul_assoc]

private theorem rapid_field_bits {s : ℕ} (hs : 2 ≤ s) :
    let d := SAT.bits s
    let t := Nat.clog 2 (16*(2*d+1))
    (t:ℝ)^2 ≤ 100 * psiOne s := by
  intro d t
  let x := lg (4*(s:ℝ))
  let y := lg x
  have hx : 2 ≤ x := by
    apply (two_le (by positivity : (0:ℝ) < 4*(s:ℝ))).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith [show (2:ℝ) ≤ s by exact_mod_cast hs]
  have hy := Encoding.log_one hx
  have hd : (d:ℝ) ≤ 4*x :=
    (SAT.bits_log hs).trans (mul_le_mul_of_nonneg_left
      (log_mono (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) s])) (by norm_num))
  have hb : lg ((16*(2*d+1):ℕ):ℝ) ≤ 8 + y := by
    apply (le_two (by positivity)).mp
    unfold y
    rw [two_add,two_log (by linarith : 0 < x),show (8:ℝ) = ↑(8:ℕ) by norm_num,two_nat]
    push_cast
    linarith only [hx,hd]
  have ht : (t:ℝ) ≤ 10 * y := by
    have h := SAT.clog_real (by omega : 1 < 16*(2*d+1))
    unfold t
    change 1 ≤ y at hy
    linarith only [h,hb,hy]
  apply (pow_le_pow_left₀ (by positivity) ht 2).trans_eq
  change (10*y)^2 = 100 * y^2
  ring

private theorem rapid_reader_loss {s z : ℕ} {B : ℝ} (hs : 2 ≤ s) (hb : 0 < B) :
    let d := SAT.bits s
    let t := Nat.clog 2 (16*(2*d+1))
    let μ := (2^t)^3
    let l := 2*t
    let M := (2^l)^d*l
    (z:ℝ) ≤ two (B * psiOne M) →
      Fixed.loss d l μ z ≤ expense ⌈5000*(400*B+1)⌉₊ s := by
  intro d t μ l M hz
  let c := 400*B+1
  let y := two (c*(t:ℝ)^2)
  have hc : 1 ≤ c := by unfold c; linarith
  have ht : 1 ≤ t := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 16*(2*d+1))
  have hq : 16*(2*d+1) ≤ 2^t := Nat.le_pow_clog (by decide) _
  have hd : d ≤ (2^t)^6 := (show d ≤ 2^t by omega).trans (Nat.le_self_pow (by decide) _)
  have hm : μ ≤ (2^t)^10 := Nat.pow_le_pow_right (by positivity) (by decide : 3 ≤ 10)
  have hl : l ≤ (2^t)^11 := by
    have h₂ : 2 ≤ 2^t := by omega
    apply (Nat.mul_le_mul h₂ (Nat.lt_two_pow_self.le : t ≤ 2^t)).trans
    rw [← sq]
    exact Nat.pow_le_pow_right (by positivity) (by decide)
  have hlog : psiOne M ≤ (20*(t:ℝ))^2 :=
    rapid_fit_log ht (show 0 < l by unfold l; omega) hd hl
  have hty : (2:ℝ)^t ≤ y := by
    rw [← two_nat]
    apply two_mono.monotone
    have htt : (t:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) t
    exact htt.trans (le_mul_of_one_le_left (sq_nonneg _) hc)
  have h₂ : 2 ≤ y := le_trans (by exact_mod_cast (show 2 ≤ 2^t by omega)) hty
  have hzy : (z:ℝ) ≤ y := by
    apply hz.trans
    apply two_mono.monotone
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hlog hb.le, sq_nonneg (t:ℝ)]
  have hd' : (d:ℝ) ≤ y^6 := le_trans (by exact_mod_cast hd : (d:ℝ) ≤ ((2:ℝ)^t)^6)
    (pow_le_pow_left₀ (by positivity) hty _)
  have hm' : (μ:ℝ) ≤ y^10 := le_trans (by exact_mod_cast hm : (μ:ℝ) ≤ ((2:ℝ)^t)^10)
    (pow_le_pow_left₀ (by positivity) hty _)
  have hl' : (l:ℝ) ≤ y^11 := le_trans (by exact_mod_cast hl : (l:ℝ) ≤ ((2:ℝ)^t)^11)
    (pow_le_pow_left₀ (by positivity) hty _)
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  unfold Fixed.loss
  push_cast
  apply (rapid_fit_loss h₂ (by positivity) (by positivity) hd' hm' hl' hzy).trans
  unfold y
  rw [two_pow]
  apply two_mono.monotone
  have hs' : (t:ℝ)^2 ≤ 100 * psiOne s := rapid_field_bits hs
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (5000*c))
    (show 0 ≤ psiOne s from sq_nonneg _))
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hs' (zero_le_one.trans hc)]

private theorem large_slots :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ s, 2 ≤ s → ∀ u, 0 < u → ∃ P : Setup D s u, s ≤ 2^P.d := by
  obtain ⟨B,hB,reader⟩ := short_reader
  let D := ⌈5000*(400*B+1)⌉₊
  have hD : 1 ≤ D := Nat.ceil_pos.mpr (by positivity)
  refine ⟨D,hD,?_⟩
  intro s hs u hu
  let d := SAT.bits s
  let t := Nat.clog 2 (16*(2*d+1))
  let μ := (2^t)^3
  let l := 2*t
  let M := (2^l)^d*l
  have ht' : 1 ≤ t := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 16*(2*d+1))
  have hl₂ : 2 ≤ l := by unfold l; omega
  let K := GaloisField 2 l
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2^l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 l (by omega)
  have hK₂ : Fintype.card K = (2^t)^2 := by
    rw [hK,← pow_mul,mul_comm t]
  have hq₂ : 16*(d*2+1) ≤ 2^t := by
    rw [mul_comm d 2]
    exact Nat.le_pow_clog (by decide) _
  have hq' : 2 ≤ 2^t := by omega
  have hK' : 2*(d*2) ≤ Fintype.card K := by
    rw [hK₂]
    exact (by omega : 2*(d*2) ≤ 2^t).trans (Nat.le_self_pow (by decide) _)
  let f : ZMod 2 →+* K := algebraMap (ZMod 2) K
  obtain ⟨E⟩ : Nonempty (K ↪ Fixed.Vec Fixed.Bit l) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,hK]
  obtain ⟨tower⟩ := Fixed.all_spaces hq' hK₂
  obtain ⟨m,_,hm,⟨A⟩⟩ := Fixed.ag tower hq₂ hu
  let J := Fixed.Index K d l
  have hJ : Fintype.card J = M := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,hK]
  have hJ' : 2 ≤ Fintype.card J := by
    rw [hJ]
    exact hl₂.trans (Nat.le_mul_of_pos_left l (by positivity))
  obtain ⟨V,T,fv,ft,dv,_,_,_,hreader,_,R,_⟩ := reader J hJ'
  let z := 1+Fintype.card V+Fintype.card T
  rw [hJ] at hreader
  have hc : Fixed.loss d l μ z ≤ expense D s := rapid_reader_loss hs hB hreader
  have hslots : s ≤ 2^d*u := ((by omega : s ≤ 4*s).trans (SAT.order_lower s)).trans
    (Nat.le_mul_of_pos_right _ hu)
  refine ⟨{
    K := K, Z := Fixed.Binary.Entry V T, W := Fixed.Binary.Output V,
    d := d, m := m, l := l, μ := μ, z := z, f := f, code := A, enc := E, reader := R,
    hl := by omega
    hq := hK', slots := hslots, length := hm, alphabet := rapid_entry_card V T, cost := hc },?_⟩
  exact (by omega : s ≤ 4*s).trans (SAT.order_lower s)


private theorem rapid_top {A : ℝ} (ha : 1 ≤ A) :
    Tendsto (rapidLoss A) atTop atTop := by
  have ht : Tendsto (fun p : ℕ => lg (lg (4*(p:ℝ)))) atTop atTop := by
    have hlog := Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
    exact hlog.comp (hlog.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ) < 4)))
  apply tendsto_atTop.2
  intro n
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop (n:ℝ))] with p h h'
  change 1 ≤ lg (lg (4*(p:ℝ))) at h
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  have h₂ : (n:ℝ) ≤ two (n:ℝ) := by
    rw [two_nat]
    exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  apply h₂.trans
  apply two_mono.monotone
  exact h'.trans ((le_self_pow₀ h (by decide : 2 ≠ (0:ℕ))).trans
    (le_mul_of_one_le_left (sq_nonneg _) ha))

private theorem rapid_sandwich {A : ℝ} (ha : 0 < A) :
    ∀ᶠ p : ℕ in atTop, 2*rapidLoss A p ≤ p ∧ rapidLoss A p ≤ stageLoss A p := by
  have hl : Tendsto (fun p : ℕ => lg p) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (4:ℝ)),eventually_ge_atTop (4:ℕ),
    hl.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=2)).bound
      (by positivity : 0 < 1/(8*A))),
    hl.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=3)).bound
      (by norm_num : (0:ℝ) < 1/16))] with p hx hp h₂ h₃
  let x := lg p
  let y := lg x
  change 4 ≤ x at hx
  have hp' : (0:ℝ) < p := by positivity
  have hy : 1 ≤ y := Encoding.log_one (by linarith)
  have hz : 2 ≤ lg (4*(p:ℝ)) := by
    apply (two_le (by positivity)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith only [show (4:ℝ) ≤ p by exact_mod_cast hp]
  have hb : lg (4*(p:ℝ)) ≤ 2*x := by
    have he : 4*(p:ℝ) ≤ (p:ℝ)^2 := by
      nlinarith only [show (4:ℝ) ≤ p by exact_mod_cast hp]
    apply (log_mono (by positivity) he).trans_eq
    unfold x lg
    rw [Real.logb_pow]
    norm_num
  have hll : lg (lg (4*(p:ℝ))) ≤ 2*y := by
    apply (le_two (by linarith : 0 < lg (4*(p:ℝ)))).mp
    apply le_trans _ (two_mono.monotone (show 1+y ≤ 2*y by linarith))
    rw [two_add,two_one,two_log (by linarith : 0 < x)]
    exact hb
  have hψ : psiOne p ≤ 4*y^2 :=
    (pow_le_pow_left₀ (zero_le_one.trans (Encoding.log_one hz)) hll 2).trans_eq (by ring)
  change ‖y^2‖ ≤ 1/(8*A) * ‖x‖ at h₂
  change ‖y^3‖ ≤ 1/16 * ‖x‖ at h₃
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h₂ h₃
  constructor
  · have hhi : A * psiOne p ≤ x/2 := by
      apply (mul_le_mul_of_nonneg_left hψ ha.le).trans
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
        (by norm_num : (0:ℝ) ≤ 4)) ha.le).trans_eq
      field_simp; norm_num
    have ht := two_mono.monotone (hhi.trans (by linarith : x / 2 ≤ lg p - (1+1)))
    rw [two_sub,two_log hp',two_add,two_one] at ht
    have hub := Nat.ceil_lt_add_one (two_nonneg (A * psiOne p))
    change 2*⌈two (A * psiOne p)⌉₊ ≤ p
    have hp₄ : (4:ℝ) ≤ p := by exact_mod_cast hp
    exact_mod_cast (show 2*(↑⌈two (A * psiOne p)⌉₊:ℝ) ≤ p by linarith)
  · apply Nat.ceil_mono
    apply two_mono.monotone
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply hψ.trans
    apply (Real.le_sqrt (by positivity) (by positivity : 0 ≤ x*y)).mpr
    linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ y)]

private theorem expense_fourth {p D : ℕ} (hp : 2 ≤ p) :
    expense D (p^4) ≤ rapidLoss (9*(D:ℝ)) p := by
  let b := lg (4*(p:ℝ))
  let y := lg b
  let a := lg (4*((p^4:ℕ):ℝ))
  have h (v : ℕ) (hv : 1 ≤ v) : 2 ≤ lg (4*(v:ℝ)) := by
    apply (two_le (by positivity)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith only [show (1:ℝ) ≤ v by exact_mod_cast hv]
  have hb : 2 ≤ b := h p (by omega)
  have ha : 2 ≤ a := h _ (one_le_pow₀ (by omega : 1 ≤ p))
  have hy : 1 ≤ y := Encoding.log_one hb
  have he : a ≤ 4*b := by
    have h' : 4*((p^4:ℕ):ℝ) ≤ (4*(p:ℝ))^4 := by
      push_cast
      linarith only [show 0 ≤ (p:ℝ)^4 by positivity]
    apply (log_mono (by positivity) h').trans_eq
    unfold b lg
    rw [Real.logb_pow]
    norm_num
  have hll : lg a ≤ 3*y := by
    apply (le_two (by linarith : 0 < a)).mp
    apply le_trans _ (two_mono.monotone (show 2+y ≤ 3*y by linarith))
    rw [two_add,two_log (by linarith : 0 < b),
      show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith
  have hψ : psiOne (p^4) ≤ 9*y^2 :=
    (pow_le_pow_left₀ (zero_le_one.trans (Encoding.log_one ha)) hll 2).trans_eq (by ring)
  apply Nat.ceil_mono
  apply two_mono.monotone
  exact (mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg (α:=ℝ) D)).trans_eq (by
    change (D:ℝ)*(9*y^2) = 9*(D:ℝ)*y^2
    ring)

theorem rapid_supply :
    ∃ (D : ℕ) (A : ℝ), 0 < A ∧ 1 ≤ D ∧
      Tendsto (rapidLoss A) atTop atTop ∧
      (∀ᶠ p : ℕ in atTop, 256 ≤ rapidLoss A p ∧ 2*rapidLoss A p ≤ p ∧
        rapidLoss A p ≤ stageLoss A p ∧
        ∀ U : ℕ, 0 < U → ∃ P : Setup D (p^4) U,
          p^4 ≤ 2^P.d ∧ Fixed.loss P.d P.l P.μ P.z ≤ rapidLoss A p) := by
  obtain ⟨D,hD,get⟩ := large_slots
  let A := 9*(D:ℝ)
  have ha : 1 ≤ A := by
    unfold A
    linarith only [show (1:ℝ) ≤ D by exact_mod_cast hD]
  have ha' := zero_lt_one.trans_le ha
  have ht := rapid_top ha
  refine ⟨D,A,ha',hD,ht,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 256),rapid_sandwich ha',
    eventually_ge_atTop 2] with p hh hs hp
  refine ⟨hh,hs.1,hs.2,?_⟩
  intro U hU
  have hlarge : 2 ≤ p^4 := hp.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨P,hP⟩ := get _ hlarge U hU
  exact ⟨P,hP,P.cost.trans (expense_fourth hp)⟩

end DirectedSteiner.Lower
