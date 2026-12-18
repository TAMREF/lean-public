import DirectedSteiner.Lower.SampleBound

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Models.Parity.Sparse Geometry

set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

private theorem selection_prices {p L U g n k C : ℕ} (hp : 0 < p) (hg : 0 < g)
    (hU : 32 ≤ U) (hc : 32*k ≤ C) (hC : 0 < C) (hwidth : L ≤ 16*(U/4)*p*g)
    (hn : n ≤ (2^L)^k) {r : ℝ} (hr : r^(C*p*g) ≤ n) : r ≤ (fuel U:ℝ)/2 := by
  let b := (fuel U:ℝ)/2
  have hb : b = (2:ℝ)^(U/4-1) := by
    unfold b fuel
    push_cast
    rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),← pow_succ,Nat.sub_add_cancel (by omega)]
  have hprice : ((2:ℝ)^L)^k ≤ b^(C*p*g) := by
    rw [hb,← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    calc
      _ ≤ 16*(U/4)*p*g*k := Nat.mul_le_mul_right _ hwidth
      _ ≤ 16*(2*(U/4-1))*p*g*k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (by omega))))
      _ = (U/4-1)*(32*k*p*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
  by_contra! hlt
  exact (pow_lt_pow_left₀ hlt (by positivity) (by positivity : C*p*g ≠ 0)).not_ge
    (hr.trans ((by exact_mod_cast hn : (n:ℝ) ≤ ((2:ℝ)^L)^k).trans hprice))

private theorem selection_cost {u : ℝ} {p L U g d : ℕ}
    (hu : 0 < u) (hp : 0 < p) (hU : 32 ≤ U) (hd : 1 ≤ d)
    (hug : 512 ≤ u*g) (hcost : p*U*g ≤ L) :
    (↑(2^(p*U*256):ℕ):ℝ) ≤ two (u*L/2) ∧ 1 ≤ u*L*d/16000 := by
  have h : 512 * ((p:ℝ)*U) ≤ u*L := by
    calc
      _ ≤ (u*g) * ((p:ℝ)*U) := mul_le_mul_of_nonneg_right hug (by positivity)
      _ = u * (↑(p*U*g:ℕ):ℝ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcost) hu.le
  constructor
  · rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat]
    apply two_mono.monotone
    push_cast
    linarith only [h]
  · have hpU : 32 ≤ p*U := hU.trans (Nat.le_mul_of_pos_left _ hp)
    have h₁ : 16000 ≤ u*L := by
      linarith only [h,show (32:ℝ) ≤ (p:ℝ)*U by exact_mod_cast hpU]
    have h₂ : u*L ≤ u*L*d :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)
    linarith

private theorem selection_size {u : ℝ} {p L d n k s : ℕ} (hu : 0 < u)
    (hk : 0 < k) (hs : 0 < s) (h : 1 ≤ u*L*d/16000)
    (hp : p ≤ 24*s*d) (hn : 2^L ≤ n) (hn' : n ≤ (2^L)^k) :
    2*two (1/(384000*(s:ℝ)*k)*u*p*lg n) ≤ two (u*L*d/8000) := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog : lg n ≤ (L:ℝ)*k := by
    apply (le_two (Nat.cast_pos.mpr hpos)).mp
    rw [← two_pow,two_nat]
    exact_mod_cast hn'
  have hsize : 1/(384000*(s:ℝ)*k)*u*p*lg n ≤ u*L*d/16000 := by
    calc
      _ ≤ 1/(384000*(s:ℝ)*k)*u*p*(L*k) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 1/(384000*(s:ℝ)*k)*u*(24*s*d)*(L*k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by positivity)) (by positivity)
      _ = _ := by field_simp; ring
  rw [← two_one,← two_add]
  exact two_mono.monotone (by linarith only [h,hsize])

theorem selection_fit {a : ℕ} (ha : 4 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → u < 1 →
    ∀ᶠ q : ℕ in atTop, ∀ (L U g d n : ℕ),
      let p := 6*q
      let k := 100000000*a*scale a
      let C := 64 + 2048*k*k
      256 ≤ g → 512 ≤ u*g → 32 ≤ U →
      p*U*g ≤ L → L ≤ 16*(U/4)*p*g → d ≥ 1 → q ≤ 4*scale a*d →
      2^L ≤ n → n ≤ (2^L)^k →
      (↑(2^(p*U*256):ℕ):ℝ) ≤ two (u*L/2) ∧
      2*two (c*u*p*lg n) ≤ two (u*L*d/8000) ∧
      ∀ r : ℝ, 1 ≤ r → r^(C*p*g) ≤ n → r ≤ (fuel U:ℝ)/2 := by
  let k := 100000000*a*scale a
  have ha' : 0 < a := by omega
  have hs : 0 < scale a := by unfold scale; positivity
  have hk : 0 < k := by unfold k; positivity
  refine ⟨1/(384000*(scale a:ℝ)*k),by positivity,?_⟩
  intro u hl _
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq L U g d n p _ C hg hug hU
    hcost hwidth hd hlin hn hn'
  have hp : 0 < p := by unfold p; positivity
  have hpd : p ≤ 24*scale a*d :=
    (Nat.mul_le_mul_left 6 hlin).trans_eq (by ring)
  have hc : 32*k ≤ C := by
    apply (Nat.le_mul_of_pos_right (32*k) hk).trans
    apply le_trans (Nat.mul_le_mul_right k (by omega : 32*k ≤ 2048*k))
    exact Nat.le_add_left _ _
  obtain ⟨ha₁,ha₂⟩ := selection_cost hl hp hU hd hug hcost
  exact ⟨ha₁,selection_size hl hk hs ha₂ hpd hn hn',
    fun _ _ hr => selection_prices hp (by omega) hU hc (by omega) hwidth hn' hr⟩

end DirectedSteiner.Lower
