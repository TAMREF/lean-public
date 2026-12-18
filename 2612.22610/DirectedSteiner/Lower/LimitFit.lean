import DirectedSteiner.Lower.EnvelopeLoss
import DirectedSteiner.Lower.Product

/-! Section 20. Fitting the graph to the two limits with a repetition count that pays for the ratio. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open SAT Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem block_budget {y t A : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (ha : 0 < A) :
    (blocksAt y t A:ℝ)*t*A ≤ y := by
  have hp : 0 < 6*t*A := by positivity
  have hf := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hy hp.le))
  unfold blocksAt
  push_cast
  linarith only [hf]

private theorem repetitions {b : ℕ} {E R : ℝ} (he : 1 ≤ E) (hb : b ≤ E) (hr : 1 ≤ R) :
    ∃ U : ℕ, 0 < U ∧ 16*b ≤ U ∧ R ≤ (↑(U/4:ℕ):ℝ) ∧ (U:ℝ) ≤ 24*E*R := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hceil := Nat.ceil_pos.mpr hR
  refine ⟨16*b+4*⌈R⌉₊,by omega,by omega,?_,?_⟩
  · exact (Nat.le_ceil R).trans (Nat.cast_le.mpr (by omega))
  · have hb' := hb.trans (le_mul_of_one_le_right (zero_le_one.trans he) hr)
    have hR' := le_mul_of_one_le_left hR.le he
    have hceil' := Nat.ceil_lt_add_one hR.le
    push_cast
    linarith only [hb',hR',hr,hceil']

theorem limits {C : ℕ} (hC : 0 < C) {x y R : ℝ} (hx : 2*C ≤ x)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hr : 1 ≤ R) :
    ∃ L U : ℕ, 0 < L ∧ 0 < U ∧
      (C:ℝ)*L ≤ x ∧ x ≤ 2*(C:ℝ)*L ∧ R ≤ (↑(U/4:ℕ):ℝ) ∧
      (U:ℝ) ≤ 24 * envelopeLoss x * R ∧
      let p := blocksAt y U (2*C*envelopeLoss x)
      0 < p → 16*bits p ≤ U ∧ p*U*overhead (p*p*L) ≤ L ∧
        (↑(p*U*overhead (p*p*L):ℕ):ℝ) ≤ y := by
  have hc : 1 ≤ (C:ℝ) := by exact_mod_cast hC
  have hc' : 0 < (C:ℝ) := Nat.cast_pos.mpr hC
  obtain ⟨he,hbits,hover⟩ := loss_bounds (by linarith only [hc,hx] : 2 ≤ x)
  obtain ⟨U,hU,hbitsU,hR,hupper⟩ := repetitions he hbits hr
  let L := ⌊x/(C:ℝ)⌋₊
  have hdiv : 1 ≤ x/(C:ℝ) := (le_div_iff₀ hc').mpr (by linarith only [hc,hx])
  have hL : 0 < L := Nat.floor_pos.mpr hdiv
  have hlo : (C:ℝ)*L ≤ x := by
    rw [mul_comm]
    exact (le_div_iff₀ hc').mp (Nat.floor_le (zero_le_one.trans hdiv))
  have hhi : x ≤ 2*(C:ℝ)*L := by
    have h : x/(C:ℝ) ≤ 2*L := Tradeoff.round_down hdiv
    exact ((div_le_iff₀ hc').mp h).trans_eq (by ring)
  refine ⟨L,U,hL,hU,hlo,hhi,hR,hupper,?_⟩
  intro p hp
  have hc₂ : 1 ≤ 2*(C:ℝ) := by linarith only [hc]
  have ha : 1 ≤ 2*(C:ℝ)*envelopeLoss x := one_le_mul_of_one_le_of_one_le hc₂ he
  have hbudget : (p:ℝ)*U*(2*(C:ℝ)*envelopeLoss x) ≤ y :=
    block_budget hy (Nat.cast_pos.mpr hU) (zero_lt_one.trans_le ha)
  have hp' : p ≤ ⌈x⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (p:ℝ) ≤ p*(U:ℝ) := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hU)
      _ ≤ p*(U:ℝ)*(2*(C:ℝ)*envelopeLoss x) := le_mul_of_one_le_right (by positivity) ha
      _ ≤ _ := hbudget.trans (hyx.trans (Nat.le_ceil x))
  have hL' : L ≤ ⌈x⌉₊ := (Nat.cast_le (α:=ℝ)).mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) hc).trans (hlo.trans (Nat.le_ceil x)))
  have hsize : p*p*L ≤ ⌈x⌉₊^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hp' hp') hL').trans_eq (by ring)
  have he' := hover (p*p*L) (by positivity) hsize
  have hcost : (↑(p*U*overhead (p*p*L):ℕ):ℝ) * (2*C) ≤ y := by
    push_cast
    calc
      _ ≤ (p:ℝ)*U*envelopeLoss x*(2*C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity)
      _ = (p:ℝ)*U*(2*C*envelopeLoss x) := by ring
      _ ≤ _ := hbudget
  refine ⟨(Nat.mul_le_mul_left 16 (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 4 hp'))).trans
    hbitsU,?_,(le_mul_of_one_le_right (by positivity) hc₂).trans hcost⟩
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hc₂)
  rw [mul_comm (L:ℝ)]
  exact hcost.trans (hyx.trans hhi)

end DirectedSteiner.Lower
