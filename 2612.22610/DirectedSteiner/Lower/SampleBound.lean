import DirectedSteiner.Lower.Success
import DirectedSteiner.Lower.Samples

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models Geometry

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem optional_margin {p U : ℕ} {ρ : ℝ} (hp : 16 ≤ p) (hf : 2 ≤ fuel U)
    (h : fuel U*p^2 ≤ 2^U) (hρ : ρ ≤ (fuel U:ℝ)/2) :
    ρ*((p:ℝ)+1) < 2^U/3 := by
  have hp' : (16:ℝ) ≤ p := by exact_mod_cast hp
  have hf' : 0 < (fuel U:ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmall : ((p:ℝ)+1)/2 < (p:ℝ)^2/3 := by nlinarith
  calc
    _ ≤ (fuel U:ℝ)/2*((p:ℝ)+1) := mul_le_mul_of_nonneg_right hρ (by positivity)
    _ = (fuel U:ℝ)*(((p:ℝ)+1)/2) := by ring
    _ < (fuel U:ℝ)*((p:ℝ)^2/3) := mul_lt_mul_of_pos_left hsmall hf'
    _ = (fuel U:ℝ)*(p:ℝ)^2/3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem sample_bound {u : ℝ} (hl : 0 < u) (hu : u < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ (I : Type) [Fintype I] (p d U M : ℕ) (S : Blocks I p d)
      (Z F C B : Type) [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
      (P : Protocol (S.Tuple (2^L)) Z F C B) (ε m ξ z : ℝ) (allowed : ℝ → Prop),
      16 ≤ p → 2 ≤ d → d ≤ Fintype.card I → Fintype.card I ≤ L → (∀ x, 3 ≤ S.count x) →
      Fintype.card I * (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^Fintype.card I⌉₊)^8 ≤ M →
      (M:ℝ) ≤ two (u*L/2) → 2*z ≤ two (u*L*d/8000) →
      P.Laws ε (1/2^U) → (∀ x, P.witness (S.history x)) →
      Truthful P → (∀ y, Few P (S.negative y) (2^U) m) →
      (2:ℝ)^U ≤ Fintype.card (Terminal p F C) → 0 < m → ξ ≤ 1/2 →
      2 ≤ fuel U → fuel U*p^2 ≤ 2^U →
      (1-ξ)*fuel U*((p:ℝ)+2) ≤ fuel U*m / (1+3*(fuel U:ℝ)*m/2^U) →
      (∀ r, 1 ≤ r → allowed r → r ≤ (fuel U:ℝ)/2) →
      S.selectedArcs P ⊆ P.unitGraph.arcs ∧
      P.unitGraph.Spans (P.unitGraph.arcs \ S.selectedArcs P) ∧
      S.Samples P.unitGraph (P.scale*(p+1)) (S.selectedArcs P)
        (S.discountBits P) (S.optionalBits P) ξ z (two (u*L)) allowed := by
  filter_upwards [Blocks.few_samples hl hu,Blocks.select_strings hl hu]
    with L fewer thin I _ p d U M S Z F C B _ _ _ _ P ε m ξ z allowed hp hd hi hiL hc hM hM'
      hz H hw htp few hk hm hξ hf hf' hgap hal
  have hJ : (0:ℝ) < 2^U := by positivity
  have hsize : z ≤ two (u*L*d/8000) := by linarith only [hz,two_pos (u*L*d/8000)]
  obtain ⟨hwD,hsD⟩ := S.discount_samples H hw htp few hJ hk hm.le
  obtain ⟨hwO,hO,hspan,hyes,hno⟩ := S.optional_samples H hw few hJ hk hm
  have rare (f : Invalid (S.Tuple (2^L)) → P.UnitEdge → Bool) (h : Wired f) :
      S.Rare f z (two (u*L)) := by
    intro W fw D hD hacc
    exact fewer I P.UnitNode W p d S f D h (by omega) (by omega) hi hiL (hD.trans hsize) hacc
  refine ⟨hO,hspan,hwD,hwO,rare _ hwD,rare _ hwO,?_,hyes,
    fun ρ hρ hallow => hno ρ (optional_margin hp hf hf' (hal ρ hρ hallow))⟩
  intro Γ hΓ hallow
  have hΓ' : (2:ℝ) ≤ Γ := by exact_mod_cast hΓ
  have hΓ₁ : (1:ℝ) ≤ Γ := by linarith
  have hΓ₀ : (0:ℝ) < Γ := by linarith
  have hΓf : (Γ:ℝ) ≤ fuel U := by linarith only [hal _ hΓ₁ hallow,hΓ₀]
  have hξ' : 0 < 1-ξ := by linarith only [hξ]
  have hρ : 0 < (1-ξ)*(Γ:ℝ) := mul_pos hξ' hΓ₀
  have hgap' : (1-ξ)*(Γ:ℝ)*(p+2) ≤ Γ*m / (1 + 3*(Γ:ℝ)*m/2^U) := by
    have hf₀ : (0:ℝ) < fuel U := hΓ₀.trans_le hΓf
    rw [mul_comm (1-ξ) (fuel U:ℝ),mul_assoc (fuel U:ℝ),mul_div_assoc] at hgap
    rw [mul_comm (1-ξ) (Γ:ℝ),mul_assoc (Γ:ℝ),mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hΓ₀.le
    apply (le_of_mul_le_mul_left hgap hf₀).trans
    exact div_le_div_of_nonneg_left hm.le (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΓf (by norm_num)) hm.le) hJ.le) _)
  obtain ⟨hpos,hneg⟩ := hsD Γ ((1-ξ)*Γ) hΓ₁
    ((mul_lt_mul_of_pos_left (by linarith : (p:ℝ)+1 < p+2) hρ).trans_le hgap')
  refine ⟨hpos,hneg,?_⟩
  intro b r E fr _ _ ok scheme hbudget
  have hprice : S.prices (S.discountBits P) Γ =
      fun y : Strings (2^L) => tariff P (S.negative (fun _ => y)) Γ := by
    funext y e
    unfold Blocks.prices Blocks.discountBits tariff
    split <;> simp
  rw [hprice]
  refine thin I r E p d b M S Z F C B P ε (2^U) m Γ ((1-ξ)*Γ) ok hd hi hc ?_ hM'
    H hw htp (fun y => few (fun _ => y)) hJ hk hΓ' hm.le hρ hgap' scheme (hbudget.trans hz)
  apply le_trans _ hM
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply max_le_max le_rfl
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hΓf 1) (by positivity)) (by positivity)

end DirectedSteiner.Lower
