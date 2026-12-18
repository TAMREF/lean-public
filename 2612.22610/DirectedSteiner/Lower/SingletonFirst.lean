import DirectedSteiner.Lower.PairLimits
import DirectedSteiner.Lower.WideSystem

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem first_growth {γ : ℝ} (hγ : 0 < γ) (hu : γ < 1/5) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ x ≤ two (x ^ γ) ∧
      32 * 1000000000 * (5 * x^γ)^5 ≤ x := by
  have big := (tendsto_rpow_atTop (by linarith : 0 < 1 - 5*γ)).eventually
    (eventually_ge_atTop (32 * 1000000000 * (5:ℝ)^5))
  have small := (isLittleO_log_rpow_atTop hγ).bound (Real.log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [big,small,eventually_ge_atTop (1:ℝ)] with x h h' hx
  have hx' : 0 < x := by linarith
  refine ⟨hx,?_,?_⟩
  · apply (le_two hx').mpr
    rw [lg,Real.logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),mul_comm]
    rw [Real.norm_of_nonneg (Real.log_nonneg hx),Real.norm_of_nonneg
      (by positivity : 0 ≤ x^γ)] at h'
    exact h'
  · change _ ≤ x ^ (1 - 5*γ) at h
    rw [Real.rpow_sub hx',Real.rpow_one,show 5*γ = γ*(↑(5:ℕ):ℝ) by norm_num; ring,
      Real.rpow_mul_natCast hx'.le] at h
    exact (show 32 * 1000000000 * (5 * x^γ)^5 =
      32 * 1000000000 * 5^5 * (x^γ)^5 by ring).trans_le
      ((le_div_iff₀ (by positivity)).mp h)

private theorem first_indices {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : 32 * 1000000000 * (5 * y)^5 ≤ x) :
    ∃ m k : ℕ, 4 ≤ m ∧ 4*y ≤ m ∧ (m:ℝ) ≤ 5*y ∧
      32*m^2 ≤ k ∧ 1000000000 * (m:ℝ)^3 * k ≤ x ∧ x ≤ 2000000000 * (m:ℝ)^3 * k := by
  let m := ⌈4*y⌉₊
  have hm : 4*y ≤ m := Nat.le_ceil _
  have hm₁ : 4 ≤ m := by exact_mod_cast (show (4:ℝ) ≤ m by linarith)
  have hm₂ : (m:ℝ) ≤ 5*y := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*y)).le.trans (by linarith)
  have hm₀ : 0 < m := by omega
  let c := 1000000000 * (m:ℝ)^3
  have hc : 0 < c := by unfold c; positivity
  let k := ⌊x/c⌋₊
  have hk : 32*m^2 ≤ k := by
    apply Nat.le_floor
    rw [le_div_iff₀ hc]
    push_cast
    calc
      _ = 32 * 1000000000 * (m:ℝ)^5 := by unfold c; ring
      _ ≤ 32 * 1000000000 * (5*y)^5 := by gcongr
      _ ≤ _ := h
  have hk₁ : 1 ≤ k := (by positivity : 0 < 32*m^2).trans_le hk
  have hk₂ : x / c ≤ 2*k := by
    have : x / c < (k:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [this,show 1 ≤ (k:ℝ) by exact_mod_cast hk₁]
  refine ⟨m,k,hm₁,hm,hm₂,hk,?_,?_⟩
  · exact (le_div_iff₀' hc).mp (Nat.floor_le (div_nonneg (by linarith) hc.le))
  · exact ((div_le_iff₀ hc).mp hk₂).trans_eq (by unfold c; ring)

private theorem first_product {x γ : ℝ} {m k L : ℕ} (hx : 0 < x)
    (hm : (m:ℝ) ≤ 5*x^γ) (h : x ≤ 2000000000 * (m:ℝ)^3 * k)
    (hl : L = 512*m*(1024*k)) :
    (1 / (2000000000^2 * 5^5)) * x^(2-5*γ) ≤ (L:ℝ)*k/2000 := by
  have hp : x^(2-5*γ) = x^2 / (x^γ)^5 := by
    rw [Real.rpow_sub hx,Real.rpow_two,show 5*γ = γ*(↑(5:ℕ):ℝ) by norm_num; ring,
      Real.rpow_mul_natCast hx.le]
  rw [hp,← mul_div_assoc,div_le_iff₀ (by positivity),hl]
  push_cast
  calc
    _ ≤ (1 / (2000000000^2 * 5^5)) * (2000000000 * (m:ℝ)^3 * k)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h 2) (by positivity)
    _ = ((m:ℝ)/5)^5 * (m*k^2) := by ring
    _ ≤ (x^γ)^5 * (m*k^2) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ (x^γ)^5 * (m*k^2) by positivity]

private theorem first_fit {m k : ℕ} (hm : 4 ≤ m) :
    4*(2^m*(4*m))*(128*k)^m ≤ (1024*k)^m := by
  have h₁ : 16 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h₂ : m ≤ 2^m := Nat.lt_two_pow_self.le
  calc
    _ = 16*m*2^m*(128*k)^m := by ring
    _ ≤ 2^m*2^m*2^m*(128*k)^m := by gcongr
    _ = _ := by rw [← mul_pow,← mul_pow,← mul_pow]; ring

private theorem first_vertex_count {n m k L : ℕ} (hn : 0 < n) (hm : 4 ≤ m)
    (hk : 0 < k) (hl : L = 512*m*(1024*k))
    (h : 1000000000 * (m:ℝ)^3 * k ≤ lg n) :
    ((2^m+1)*(2^L)^(4*m*(4*m)))^60 ≤ n := by
  have hm₀ : 0 < m := by omega
  have hlo : m ≤ m^3*k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ hk)
  have hsize : ((m+1)+L*(4*m*(4*m)))*60 ≤ 1000000000*m^3*k := by
    rw [hl]
    linarith only [hlo,hm]
  have h₁ : 2^m + 1 ≤ 2^(m+1) := by
    rw [pow_succ]
    have : 0 < 2^m := by positivity
    omega
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h₁) _).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat]
  apply (two_le (Nat.cast_pos.mpr hn)).mpr
  apply (Nat.cast_le (α:=ℝ)).mpr hsize |>.trans
  push_cast
  exact h

private theorem first_rank_fit {m t L : ℕ} (hm : m ≤ t) (ht : 16 ≤ t)
    (hl : L = 128*t) :
    t * (max 65536 ⌈2*(↑(2^m:ℕ):ℝ)*2^t⌉₊)^8 ≤ 2^L := by
  have h : max 65536 ⌈2*(↑(2^m:ℕ):ℝ)*2^t⌉₊ ≤ 2^(3*t) := by
    apply max_le
    · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ 3*t)
    · apply Nat.ceil_le.mpr
      have h₁ : 2*2^m*2^t ≤ 2^(3*t) := by
        rw [← pow_succ',← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h₁
  apply (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h 8)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem first_margin {m k : ℕ} {x y : ℝ} (hm : 4 ≤ m) (hk : 0 < k)
    (h : 1000000000 * (m:ℝ)^3 * k ≤ x) (hx : x ≤ two y) (hy : 4*y ≤ m) :
    ((4*m*(1024*k):ℕ):ℝ) + 4 ≤ two (-y) * (↑(2^m:ℕ):ℝ) := by
  have hm₀ : 0 < m := by omega
  have h₁ : m*k ≤ m^3*k := Nat.mul_le_mul_right k (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have h₂ : 0 < m*k := by positivity
  have h₃ : 4*m*(1024*k)+4 ≤ 1000000000*m^3*k := by linarith only [h₁,h₂]
  have h₄ : ((4*m*(1024*k):ℕ):ℝ) + 4 ≤ 1000000000*(m:ℝ)^3*k := by exact_mod_cast h₃
  apply (h₄.trans (h.trans hx)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat,← two_add]
  apply two_mono.monotone
  linarith only [hy,Nat.cast_nonneg (α:=ℝ) m]

theorem singleton_first {γ : ℝ} (hγ : 0 < γ) (hu : γ < 1/5) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      let x := lg n
      let ρ := 2 - two (-(x^γ))
      (FormAt n S 2 ρ ∨ CircuitAt n S 2 ρ) → c*x^(2-5*γ) ≤ lg S := by
  have htop : Tendsto (fun n : ℕ => lg n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  refine ⟨1/(2000000000^2 * 5^5),by positivity,?_⟩
  filter_upwards [htop.eventually (first_growth hγ hu),eventually_gt_atTop (0:ℕ)]
    with n hn hn₀ S x ρ suff
  let y := x^γ
  have hx : 1 ≤ x := hn.1
  have hy : 1 ≤ y := Real.one_le_rpow hx hγ.le
  obtain ⟨m,k,hm,hm₁,hm₂,hk,hlo,hhi⟩ := first_indices hx hy hn.2.2
  let q := 1024*k
  let p : ℕ := 2^m
  let t := 4*m*q
  let L := 512*m*q
  have hm₀ : 0 < m := by omega
  have hk₂ : 2 ≤ k := by
    have : 0 < m^2 := by positivity
    omega
  have hk₀ : 0 < k := by omega
  have hq : 0 < q := by unfold q; positivity
  have ht₁ : m ≤ t := by
    have : 4*m ≤ 4*m*q := Nat.le_mul_of_pos_right _ hq
    unfold t
    omega
  have ht₂ : 16 ≤ t := by
    apply (by omega : 16 ≤ 4*m).trans
    exact Nat.le_mul_of_pos_right _ hq
  have hL₁ : L = 128*t := by unfold L t; ring
  have hL : 2000 ≤ L := by omega
  have ηlt : two (-y) < 1 := (two_mono (by linarith : -y < 0)).trans_eq two_zero
  have margin : (t:ℝ)+4 ≤ two (-y)*(p:ℝ) := first_margin hm hk₀ hlo hn.2.1 hm₁
  have ht : t ≤ p := by
    have h' := mul_le_mul_of_nonneg_right ηlt.le (Nat.cast_nonneg p)
    exact_mod_cast (show (t:ℝ) ≤ p by linarith)
  have hmL : m ≤ L / 1000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
    unfold L q
    have h : 512*m*1024 ≤ 512*m*(1024*k) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hk₀)
    omega
  have htk : k ≤ t := by
    apply le_trans _ (Nat.le_mul_of_pos_left q (by positivity : 0 < 4*m))
    unfold q
    omega
  have hs : 8*m*(4*m) ≤ k := by rw [show 8*m*(4*m) = 32*m^2 by ring]; exact hk
  have ht₃ : 4*m*q + m*t < t*(4*m) := by
    have hmt : 4*t ≤ m*t := Nat.mul_le_mul_right _ hm
    change t + m*t < t*(4*m)
    linarith only [hmt,ht₂]
  obtain ⟨B,hB,hbad⟩ := Models.Parity.Wide.wide_system hm₀ hq (by unfold q; omega) hk₀
    (first_fit (k:=k) hm) hs ht (le_refl p) ht₃
  have hc : Fintype.card (Models.Parity.Wide.Var m q) = t := Fintype.card_fin _
  have hf := first_product (by linarith : 0 < x) hm₂ hhi (show L = 512*m*(1024*k) from rfl)
  refine hf.trans (pair_limits B (by positivity) hk₂ (htk.trans_eq hc.symm) hL
    (hc.trans_le (ht.trans (Nat.pow_le_pow_right (by decide) hmL)))
    (fun z => (hbad z).le) ηlt margin hB
    (first_vertex_count hn₀ hm hk₀ rfl hlo) ?_)
  rcases suff with h|h
  · refine Or.inl ⟨h,?_⟩
    rw [hc]
    exact first_rank_fit ht₁ ht₂ hL₁
  · exact Or.inr h

end DirectedSteiner.Lower
