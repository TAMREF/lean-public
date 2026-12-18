import DirectedSteiner.Fixed.Transfer
import DirectedSteiner.SAT.Asymptotic

/-! Uniform subpolynomial overhead of the actual matching-vector reader
for every polynomial table size, with an explicit code length factor. -/

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Fixed.Transfer

def fieldBits (q : ℕ) := Nat.clog 2 (q^2)
def readerBits (d q : ℕ) := Encoding.length (Encoding.Dimensions ((q^2)^d * fieldBits q))
def overhead (d q μ : ℕ) := loss d (fieldBits q) μ (readerBits d q)

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem scaled_log {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, lg (c * lg p) ≤ δ * (c * lg p) := by
  have ht : Tendsto (fun p : ℕ => lg p) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have ev : ∀ᶠ x : ℝ in atTop, lg x ≤ δ * x := by
    filter_upwards [(Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=1)).bound hd,
      eventually_ge_atTop (2:ℝ)] with x h hx
    have hlog := Encoding.log_one hx
    change ‖lg x ^ 1‖ ≤ δ * ‖x‖ at h
    rwa [pow_one, Real.norm_of_nonneg (by positivity : 0 ≤ lg x),
      Real.norm_of_nonneg (by positivity : 0 ≤ x)] at h
  exact (ht.const_mul_atTop hc).eventually ev

private theorem log_poly {e M p : ℕ} (hM : 0 < M) (hMp : M ≤ p^e) :
    lg M ≤ (e:ℝ) * lg p := by
  have h := log_mono (by positivity : (0:ℝ) < M) (by exact_mod_cast hMp : (M:ℝ) ≤ (p:ℝ)^e)
  unfold lg at h ⊢
  rwa [Real.logb_pow] at h

private theorem field_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, 2 ≤ q → q^2 ≤ p^88 → (fieldBits q : ℝ) ≤ (p:ℝ)^δ := by
  filter_upwards [scaled_log (by norm_num : (0:ℝ) < 89) (by positivity : 0 < δ/89),
    eventually_ge_atTop (2:ℕ)] with p h hp q hq hqp
  have xp : 1 ≤ lg p := Encoding.log_one (by exact_mod_cast hp)
  have hq2 : 4 ≤ q^2 := Nat.pow_le_pow_left hq 2
  apply (SAT.clog_real (by omega : 1 < q^2)).trans
  have hi := log_poly (by omega : 0 < q^2) hqp
  rw [show ((88:ℕ):ℝ) = 88 by norm_num] at hi
  refine le_trans (b := 89 * lg p) (by linarith only [xp,hi]) ?_
  rw [← SAT.real_two (by positivity)]
  apply (le_two (by positivity)).mpr
  exact h.trans_eq (by ring)

private theorem loss_estimate {u d L μ z : ℝ} (hu : 12 ≤ u) (hd : d ≤ u)
    (hL : 0 ≤ L) (hL' : L ≤ u) (hμ : 0 ≤ μ) (hμ' : μ ≤ u^4)
    (hz' : z ≤ u) :
    2 + d*L + μ*L + z*(μ*L*(8*L)) ≤ u^8 := by
  have hu' : 1 ≤ u := by linarith
  calc
    _ ≤ 2 + u*u + u^4*u + u*(u^4*u*(8*u)) := by gcongr
    _ ≤ 12 * u^7 := by
      linarith only [one_le_pow₀ (n:=7) hu', pow_le_pow_right₀ hu' (by decide : 2 ≤ (7:ℕ)),
        pow_le_pow_right₀ hu' (by decide : 5 ≤ (7:ℕ))]
    _ ≤ u * u^7 := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := (pow_succ' ..).symm

private theorem table_size {d q p : ℕ} (hd : 0 < d) (hq : 2 ≤ q) (hqp : q^2 ≤ p^88) :
    4 ≤ (q^2)^d * fieldBits q ∧ (q^2)^d * fieldBits q ≤ p^(88*(d+1)) := by
  have hq2 : 4 ≤ q^2 := Nat.pow_le_pow_left hq 2
  have hlo : 0 < fieldBits q := Nat.clog_pos (by decide : 1 < 2) (lt_of_lt_of_le (by decide) hq2)
  have hhi : fieldBits q ≤ q^2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  constructor
  · exact hq2.trans ((Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_right _ hlo))
  · calc
      _ ≤ (q^2)^d * q^2 := Nat.mul_le_mul_left _ hhi
      _ = (q^2)^(d+1) := (pow_succ ..).symm
      _ ≤ (p^88)^(d+1) := Nat.pow_le_pow_left hqp _
      _ = _ := (pow_mul ..).symm

private theorem loss_small (len : ℕ → ℕ)
    (hreader : ∀ e : ℕ, ∀ {η : ℝ}, 0 < η → ∀ᶠ p : ℕ in atTop,
      ∀ M : ℕ, 4 ≤ M → M ≤ p^e → (len M : ℝ) ≤ (p:ℝ)^η)
    {d : ℕ} (heq : ∀ q, readerBits d q = len ((q^2)^d * fieldBits q))
    (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ q μ : ℕ, 2 ≤ q → q ≤ p^44 → (μ:ℝ) ≤ (p:ℝ)^(ε/2) →
      (overhead d q μ : ℝ) ≤ (p:ℝ)^ε := by
  let δ := ε / 8
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun p : ℕ => (p:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hreader (88*(d+1)) hδ, field_small hδ,
    ht.eventually (eventually_ge_atTop (max 12 (d:ℝ)))] with p hr hf hu q μ hq hqp hμ
  let u := (p:ℝ)^δ
  have hq88 : q^2 ≤ p^88 := by
    rw [show (88:ℕ) = 44*2 by decide, pow_mul]
    exact Nat.pow_le_pow_left hqp 2
  obtain ⟨hM,hMp⟩ := table_size hd hq hq88
  have hpow4 : (p:ℝ)^(ε/2) = u^4 := by
    unfold u δ
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    ring_nf
  have hpow8 : (p:ℝ)^ε = u^8 := by
    unfold u δ
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [hpow8, overhead, heq, loss]
  push_cast
  exact loss_estimate (le_trans (le_max_left ..) hu) (le_trans (le_max_right ..) hu)
    (by positivity) (hf q hq hq88) (by positivity) (hμ.trans_eq hpow4) (hr _ hM hMp)

private theorem length_eq {D : Type} [Fintype D] (i j : DecidableEq D) :
    @Encoding.length D _ i = @Encoding.length D _ j :=
  congrArg (@Encoding.length D _) (Subsingleton.elim i j)

private theorem reader_eq (d q : ℕ) :
    readerBits d q =
      (fun M => Encoding.length (Encoding.Dimensions M)) ((q^2)^d * fieldBits q) := by
  unfold readerBits
  exact length_eq _ _

theorem reader_small (e : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ M : ℕ, 4 ≤ M → M ≤ p^e →
      (Encoding.length (Encoding.Dimensions M) : ℝ) ≤ (p:ℝ)^ε := by
  let c := (e:ℝ) + 1
  have hc : 0 < c := by unfold c; positivity
  let δ := (ε / (79 * c))^2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [scaled_log hc hδ, eventually_ge_atTop (2:ℕ)] with p h hp M hM hMp
  have xp : 1 ≤ lg p := Encoding.log_one (by exact_mod_cast hp)
  have hlog : lg M ≤ c * lg p := by
    unfold c
    linarith only [xp,log_poly (by omega : 0 < M) hMp]
  have hlg := Encoding.log_input hM
  have hll := Encoding.log_one hlg
  have hi := (log_mono (by positivity : 0 < lg M) hlog).trans h
  apply (Encoding.length_bound hM).trans
  rw [← SAT.real_two (by positivity)]
  apply two_mono.monotone
  apply (le_div_iff₀' (by norm_num : (0:ℝ) < 79)).mp
  rw [Encoding.rate, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  refine (mul_le_mul hlog hi (by positivity) (by positivity)).trans_eq ?_
  unfold δ
  field_simp

theorem overhead_small {d : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ q μ : ℕ, 2 ≤ q → q ≤ p^44 → (μ:ℝ) ≤ (p:ℝ)^(ε/2) →
      (overhead d q μ : ℝ) ≤ (p:ℝ)^ε := by
  exact loss_small (fun M => Encoding.length (Encoding.Dimensions M)) reader_small
    (reader_eq d) hd he

end DirectedSteiner.Fixed.Transfer
