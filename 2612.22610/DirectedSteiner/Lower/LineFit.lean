import DirectedSteiner.Lower.CodedGraph

/-! The two-cost common formulation part of Section 15.
Both the threshold and the price exponent depend on p alone. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

def lineLoss (A : ℝ) (p : ℕ) := ⌈two (A * Real.sqrt (lg p * lg (lg p)))⌉₊

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem fit_small {A : ℝ} (ha : 8 ≤ A) :
    ∀ᶠ p : ℕ in atTop, 256 ≤ lineLoss A p ∧ 2*lineLoss A p ≤ p := by
  have ha' : 0 < A := by linarith
  have hl : Tendsto (fun p : ℕ => lg p) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (4:ℝ)),eventually_ge_atTop (4:ℕ),
    hl.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=1)).bound
      (by positivity : 0 < (1/(2*A))^2))] with p hx hp h
  have hy : 1 ≤ lg (lg p) := Encoding.log_one (by linarith)
  change ‖lg (lg p) ^ 1‖ ≤ (1/(2*A))^2 * ‖lg p‖ at h
  rw [pow_one,Real.norm_of_nonneg (by positivity : 0 ≤ lg (lg p)),
    Real.norm_of_nonneg (by positivity : 0 ≤ lg p)] at h
  have hlo : 1 ≤ Real.sqrt (lg p * lg (lg p)) := by
    apply (Real.le_sqrt zero_le_one (by positivity)).mpr
    rw [one_pow]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hy
  have hhi : A * Real.sqrt (lg p * lg (lg p)) ≤ lg p / 2 := by
    apply (le_div_iff₀' ha').mp
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ lg p)).trans_eq
      (by field_simp)⟩
  have hp' : (0:ℝ) < p := by positivity
  constructor
  · have h8 : two 8 ≤ two (A * Real.sqrt (lg p * lg (lg p))) :=
      two_mono.monotone (ha.trans (le_mul_of_one_le_right ha'.le hlo))
    rw [show (8:ℝ) = ↑(8:ℕ) by norm_num,two_nat] at h8
    exact_mod_cast h8.trans (Nat.le_ceil _)
  · have h2 := two_mono.monotone (hhi.trans (by linarith : lg p / 2 ≤ lg p - (1+1)))
    rw [two_sub,two_log hp',two_add,two_one] at h2
    have hub := Nat.ceil_lt_add_one
      (two_nonneg (A * Real.sqrt (lg p * lg (lg p))))
    unfold lineLoss
    have hp₄ : (4:ℝ) ≤ p := by exact_mod_cast hp
    exact_mod_cast (show 2*(↑⌈two (A * Real.sqrt (lg p * lg (lg p)))⌉₊:ℝ) ≤ p by linarith)

private theorem fourth_root (n : ℕ) (hn : 1 ≤ n) :
    let r := Nat.sqrt (Nat.sqrt n)
    (r^2)^2 ≤ n ∧ n ≤ (2^r)^4 ∧ 1 ≤ r := by
  intro r
  refine ⟨(Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _),?_,?_⟩
  · have hr : r+1 ≤ 2^r := Nat.lt_two_pow_self
    have h₂ : Nat.sqrt n + 1 ≤ (2^r)^2 :=
      (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left hr _)
    apply ((Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left h₂ _)).trans_eq
    rw [← pow_mul]
  · exact Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)

private theorem fit_sizes {n r L U : ℕ}
    (hn : n ≤ (2^r)^4) (hr : 1 ≤ r) (hL : SAT.bits L ≤ 2^r) (hU : U ≤ L) :
    let d := 4*n
    let μ := 4*(2*d+1)
    let l := SAT.bits ((2*d+1)*U)
    d ≤ (2^r)^6 ∧ μ ≤ (2^r)^10 ∧ l ≤ (2^r)^11 := by
  intro d μ l
  let t := (2:ℕ)^r
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have ht' : 0 < t := by omega
  have h4 : 4 ≤ t^2 := Nat.pow_le_pow_left ht 2
  have hd : d ≤ t^6 := (Nat.mul_le_mul h4 hn).trans_eq (pow_add t 2 4).symm
  have hμ : μ ≤ t^10 := by
    have hx : 2*d+1 ≤ t^8 := by
      rw [show 8=2+6 by decide,pow_add]
      apply le_trans _ (Nat.mul_le_mul_right _ h4)
      have := pow_pos ht' 6
      omega
    exact (Nat.mul_le_mul h4 hx).trans_eq (pow_add t 2 8).symm
  have hl : l ≤ 2*d+1 + SAT.bits L := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,mul_left_comm 4]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le ((Nat.mul_le_mul_left 4 hU).trans (SAT.order_lower L))
  refine ⟨hd,hμ,hl.trans ?_⟩
  rw [pow_succ' (2^r) 10]
  apply le_trans _ (Nat.mul_le_mul_right _ ht)
  have h1 := hL.trans (Nat.le_self_pow (by decide : 10 ≠ 0) (2^r))
  unfold μ t at hμ
  omega

private theorem fit_log {r d l : ℕ} (hr : 1 ≤ r) (hl : 0 < l)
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

private theorem fit_loss {u d l μ z : ℝ} (h : 2 ≤ u)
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

theorem line_fit {B : ℝ} (hb : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p : ℕ in atTop, ∀ L : ℕ,
      SAT.bits L ≤ 2^(Nat.sqrt (Nat.sqrt (SAT.bits p))) →
      ∀ U : ℕ, 0 < U → U ≤ L →
      let d := 4*SAT.bits p
      let μ := 4*(2*d+1)
      let l := SAT.bits ((2*d+1)*U)
      let M := (2^l)^d*l
      ∀ z : ℕ, (z:ℝ) ≤ two (B * (lg (lg (4*(M:ℝ))))^2) →
        Fixed.loss d l μ z ≤ lineLoss A p ∧ 256 ≤ lineLoss A p ∧ 2*lineLoss A p ≤ p := by
  let c := 400*B+1
  let A := 100*c
  have hc : 1 ≤ c := by unfold c; linarith
  have ha : 8 ≤ A := by unfold A; linarith
  refine ⟨A, by linarith, ?_⟩
  filter_upwards [fit_small ha,eventually_ge_atTop (4:ℕ)] with p small hp L hL U hu uL
  intro d μ l M z hz
  refine ⟨?_, small⟩
  let r := Nat.sqrt (Nat.sqrt (SAT.bits p))
  obtain ⟨hr4,hn,hr⟩ := fourth_root (SAT.bits p) (le_trans (by decide) (SAT.bits_lower (by omega)))
  obtain ⟨hd,hm,hl⟩ := fit_sizes hn hr hL uL
  have hl' : 0 < l := lt_of_lt_of_le (by decide : 0 < 2)
    (SAT.bits_lower (by positivity : 0 < (2*d+1)*U))
  have hlog := fit_log (r:=r) (d:=d) (l:=l) hr hl' hd hl
  let t := two (c*(r:ℝ)^2)
  have hrt : (2:ℝ)^r ≤ t := by
    rw [← two_nat]
    apply two_mono.monotone
    have hrr : (r:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) r
    exact hrr.trans (le_mul_of_one_le_left (sq_nonneg _) hc)
  have ht : 2 ≤ t := by
    apply le_trans _ hrt
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hr : 2 ≤ 2^r)
  have hzt : (z:ℝ) ≤ t := by
    apply hz.trans
    apply two_mono.monotone
    unfold c
    change (lg (lg (4*(M:ℝ))))^2 ≤ (20*(r:ℝ))^2 at hlog
    linarith only [mul_le_mul_of_nonneg_left hlog hb.le, sq_nonneg (r:ℝ)]
  have hd' : (d:ℝ) ≤ t^6 := le_trans (by exact_mod_cast hd : (d:ℝ) ≤ ((2:ℝ)^r)^6)
    (pow_le_pow_left₀ (by positivity) hrt _)
  have hm' : (μ:ℝ) ≤ t^10 := le_trans (by exact_mod_cast hm : (μ:ℝ) ≤ ((2:ℝ)^r)^10)
    (pow_le_pow_left₀ (by positivity) hrt _)
  have hlu : (l:ℝ) ≤ t^11 := le_trans (by exact_mod_cast hl : (l:ℝ) ≤ ((2:ℝ)^r)^11)
    (pow_le_pow_left₀ (by positivity) hrt _)
  have hrt' : (r:ℝ)^2 ≤ 2*Real.sqrt (lg p*lg (lg p)) := by
    have hp2 : 2 ≤ lg p := by
      apply (two_le (by positivity : (0:ℝ) < p)).mp
      rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
      exact_mod_cast hp
    have hLL := Encoding.log_one hp2
    have hh := SAT.bits_log (by omega : 2 ≤ p)
    have h4 : ((r:ℝ)^2)^2 ≤ (SAT.bits p:ℝ) := by exact_mod_cast hr4
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [h4,hh,le_mul_of_one_le_right (by positivity : 0≤lg p) hLL]
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  unfold Fixed.loss
  push_cast
  apply (fit_loss ht (by positivity) (by positivity) hd' hm' hlu hzt).trans
  unfold t
  rw [two_pow]
  apply two_mono.monotone
  unfold A
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hrt' (by linarith : 0 ≤ c)]

end DirectedSteiner.Lower
