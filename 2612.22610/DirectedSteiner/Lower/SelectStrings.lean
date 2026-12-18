import DirectedSteiner.Lower.SelectRank
import DirectedSteiner.Lower.SharedCircuit
import DirectedSteiner.Lower.Joint

noncomputable section
open Finset Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Models Geometry

def TwoPrices {X : Type} (Γ : ℝ) (w : X × X → ℝ) := ∀ e, w e = 1 ∨ w e = Γ

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem selection_scales {u : ℝ} (hu : 0 < u) :
    ∀ᶠ L : ℕ in atTop, 4 ≤ u*L ∧ lg L ≤ u*L/2 := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (4/u)),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=1)).bound
      (by positivity : 0 < u/2))] with L hL h
  change ‖lg L ^ 1‖ ≤ u/2 * ‖(L:ℝ)‖ at h
  rw [pow_one,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ L)] at h
  exact ⟨(div_le_iff₀' hu).mp hL,
    ((le_abs_self (lg L)).trans h).trans_eq (by ring)⟩

private theorem selection_contradiction {d size K : ℕ} {x : ℝ}
    (hd : 0 < d) (hx : 4 ≤ x) (hK : two (x/4) < K) (hs : (size:ℝ) ≤ two (x*d/8000))
    (h : K^d ≤ size^20) : False := by
  have hlt : two (x/4*d) < two (x*d/8000*20) := by
    rw [← two_pow,show (20:ℝ) = (↑(20:ℕ):ℝ) by norm_num,← two_pow]
    apply lt_of_lt_of_le (pow_lt_pow_left₀ hK (two_nonneg _) hd.ne')
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hs 20)
    exact_mod_cast h
  have hs' := two_mono.lt_iff_lt.mp hlt
  linarith only [hs',mul_pos (by linarith : 0 < x) (Nat.cast_pos.mpr hd : (0:ℝ) < d)]

theorem singleton_dialogue {X T r E : Type} [Fintype r] [AddCommGroup E] [Module ℝ E]
    {G : Layered X T} {Γ ρ : ℝ}
    (h : HasFormulation G Γ ρ r E ∨ HasLinearFormulation G Γ ρ r E) :
    Selects G (TwoPrices Γ) ρ 0 r E := by
  obtain ⟨L,z,Y,hY⟩ := h.elim id diagonal_lift
  choose f u rep bound using fun w : {w // TwoPrices (X:=X) Γ w} => hY w.val w.property
  refine ⟨fun i => i.elim0,fun _ => L,fun _ => z,fun _ => Y,
    fun _ w => if hw : TwoPrices Γ w then f ⟨w,hw⟩ else 0,
    fun _ w => if hw : TwoPrices Γ w then u ⟨w,hw⟩ else 0,?_⟩
  intro w hw A hA t _
  obtain ⟨hp,he,hc⟩ := rep ⟨w,hw⟩ A hA.1 hA.2.1 hA.2.2
  simp only [dite_eq_left hw]
  exact ⟨hp,he,hc,bound ⟨w,hw⟩⟩

theorem Blocks.select_strings {u : ℝ} (hl : 0 < u) (hu : u < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ (I r E : Type) [Fintype I] [Fintype r] [AddCommGroup E] [Module ℝ E]
      (p d b M : ℕ) (S : Blocks I p d)
      (Z F C B : Type) [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
      (P : Protocol (S.Tuple (2^L)) Z F C B) (ε J m Γ ρ : ℝ)
      (ok : (P.UnitEdge → ℝ) → Prop),
      2 ≤ d → d ≤ Fintype.card I → (∀ x, 3 ≤ S.count x) →
      Fintype.card I * (max 65536 ⌈2*(p:ℝ)*(Γ-1)*2^Fintype.card I⌉₊)^8 ≤ M →
      (M:ℝ) ≤ two (u*L/2) →
      P.Laws ε (1/J) → (∀ x, P.witness (S.history x)) →
      Truthful P → (∀ y : Strings (2^L), Few P (S.negative (fun _ => y)) J m) →
      0 < J → J ≤ Fintype.card (Terminal p F C) → 2 ≤ Γ → 0 ≤ m → 0 < ρ →
      ρ*(p+2) ≤ Γ*m / (1 + 3*Γ*m/J) →
      Selects P.unitGraph ok ρ b r E →
      (↑(2^b * (Fintype.card r + 1):ℕ):ℝ) ≤ two (u*L*d/8000) →
      ((univ.filter fun y : Strings (2^L) =>
        ok (tariff P (S.negative (fun _ => y)) Γ)).card:ℝ) ≤ two (two (u*L)) := by
  filter_upwards [selection_scales hl] with L hL I r E _ _ _ _ p d b M S Z F C B _ _ _ _ P
    ε J m Γ ρ ok hd hi hc hsize hM H hw htp few hJ hk hΓ hm hr hgap sel small
  have hpos : 1 ≤ (L:ℝ) := by
    linarith only [hL.1,mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg L)]
  have hN : 2 ≤ 2^L := Nat.pow_le_pow_right (by decide : 0 < 2) (by exact_mod_cast hpos : 1 ≤ L)
  let K := ⌊two (u*L/2)⌋₊
  have hMK : M ≤ K := Nat.le_floor hM
  have hK : two (u*L/4) < (K:ℝ) := by
    have h₁ : 2 ≤ two (u*L/4) :=
      two_one.symm.le.trans (two_mono.monotone (by linarith only [hL.1]))
    have h₂ : two (u*L/4) * two (u*L/4) < (K:ℝ) + 1 := by
      rw [← two_add,show u*L/4 + u*L/4 = u*L/2 by ring]
      exact Nat.lt_floor_add_one _
    nlinarith only [h₁,h₂]
  let U := univ.filter fun y : Strings (2^L) => ok (tariff P (S.negative (fun _ => y)) Γ)
  have bound : U.card ≤ (2^L)^K := by
    apply few_strings U hN (Nat.cast_pos.mp ((two_pos _).trans hK))
    intro inc ext hgood he
    have h := S.select_rank hd hi hc (hsize.trans hMK) H hw htp few hJ hk hΓ hm hr hgap
      sel inc ext he (fun y => (mem_filter.mp (hgood y)).2)
    exact selection_contradiction (by omega) hL.1 hK small h
  apply (Nat.cast_le (α:=ℝ)).mpr bound |>.trans
  rw [← pow_mul,Nat.cast_pow,Nat.cast_ofNat,← two_nat]
  apply two_mono.monotone
  rw [Nat.cast_mul]
  have hL' := (le_two (show 0 < (L:ℝ) by linarith)).mpr hL.2
  apply (mul_le_mul hL' (Nat.floor_le (two_nonneg _)) (Nat.cast_nonneg K) (two_nonneg _)).trans_eq
  rw [← two_add,show u*L/2 + u*L/2 = u*L by ring]

end DirectedSteiner.Lower
