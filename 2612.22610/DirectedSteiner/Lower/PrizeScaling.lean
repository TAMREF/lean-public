import Mathlib.Algebra.Order.Archimedean.Real.Basic
import DirectedSteiner.Lower.WeightedRules

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def quantum (P : ℝ) (k : ℕ) := P / (2*k)

def floorPrize (P : ℝ) (k : ℕ) (p : V → ℝ) (v : V) := ⌊p v / quantum P k⌋₊


set_option linter.unusedSectionVars false in
theorem scale_prizes {k : ℕ} {P : ℝ} {p : V → ℝ} {T : Finset V}
    (hP : 0 < P) (hk : 0 < k) (ht : T.card ≤ k) (hp : ∀ t ∈ T, 0 ≤ p t ∧ p t ≤ P) :
    let q := floorPrize P k p
    (∑ t ∈ T, q t) ≤ 2*k^2 ∧
    ∀ S ⊆ T, let x := quantum P k * gain (fun t => (q t : ℝ)) S
             x ≤ gain p S ∧ gain p S ≤ x + P/2 ∧ (P ≤ gain p S → gain p S ≤ 2*x) := by
  let δ := quantum P k
  let q := floorPrize P k p
  have hd : 0 < δ := by unfold δ quantum; positivity
  have hlo (t : V) (h : t ∈ T) : (q t : ℝ) * δ ≤ p t :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hp t h).1 hd.le))
  have hhi (t : V) : p t ≤ δ * q t + δ := by
    have h : p t / δ < (q t : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ hd).mp h]
  constructor
  · have bound (t : V) (h : t ∈ T) : q t ≤ 2 * k := by
      have hd' : (2 * (k : ℝ)) * δ = P := by
        unfold δ quantum
        field_simp
      have hq : (q t : ℝ) ≤ 2 * k :=
        le_of_mul_le_mul_right (((hlo t h).trans (hp t h).2).trans_eq hd'.symm) hd
      exact_mod_cast hq
    calc
      _ ≤ T.card • (2*k) := sum_le_card_nsmul T q _ bound
      _ = T.card * (2*k) := by rw [smul_eq_mul]
      _ ≤ k * (2*k) := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  intro S hs
  have low : δ * gain (fun t => (q t : ℝ)) S ≤ gain p S := by
    rw [gain,gain,mul_sum]
    exact sum_le_sum fun t h => (mul_comm δ (q t : ℝ)).trans_le (hlo t (hs h))
  have high : gain p S ≤ δ * gain (fun t => (q t : ℝ)) S + P/2 := by
    calc
      _ ≤ ∑ t ∈ S, (δ * q t + δ) := sum_le_sum fun t _ => hhi t
      _ = δ * gain (fun t => (q t : ℝ)) S + S.card * δ := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,gain]
      _ ≤ δ * gain (fun t => (q t : ℝ)) S + k * δ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((card_le_card hs).trans ht)) hd.le)
      _ = _ := by
        congr 1
        unfold δ quantum
        field_simp
  exact ⟨low,high,fun h => by linarith only [h,high]⟩

theorem recover_scale {k : ℕ} {P β : ℝ} {p : V → ℝ} {T S U : Finset V}
    (hP : 0 < P) (hk : 0 < k) (ht : T.card ≤ k) (hp : ∀ t ∈ T, 0 ≤ p t ∧ p t ≤ P)
    (hs : S ⊆ T) (hu : U ⊆ T) (hm : P ≤ gain p S) (hb : 0 ≤ β)
    (ha : gain (fun t => (floorPrize P k p t : ℝ)) S ≤
        β * gain (fun t => (floorPrize P k p t : ℝ)) U) :
    gain p S ≤ 2*β * gain p U := by
  have hs' := (scale_prizes hP hk ht hp).2 S hs
  have hu' := (scale_prizes hP hk ht hp).2 U hu
  have hd : 0 < quantum P k := by unfold quantum; positivity
  apply (hs'.2.2 hm).trans
  calc
    _ ≤ 2 * (quantum P k * (β * gain (fun t => (floorPrize P k p t : ℝ)) U)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hd.le) (by norm_num)
    _ = 2 * β * (quantum P k * gain (fun t => (floorPrize P k p t : ℝ)) U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu'.1 (by positivity)

end DirectedSteiner.Rounding.Prize
