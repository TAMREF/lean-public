import DirectedSteiner.Lower.Geometry
import DirectedSteiner.Tradeoff.Attempt

/-! Parameters for a graph on a polynomial number of vertices in
the symbol alphabet. The charges include the port expansion. -/
noncomputable section
open Filter
namespace DirectedSteiner.Lower.Geometry
open SAT

set_option maxHeartbeats 3000000

private theorem budget_fuel {p U : ℕ} (hp : 0 < p) (hu : 16 * bits p ≤ U) :
    2 ≤ fuel U ∧ fuel U * p^2 ≤ 2^U := by
  have hb := bits_lower hp
  have h : p ≤ 2^bits p := (by omega : p ≤ 4*p).trans (order_lower p)
  constructor
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ U/4)
  · apply (Nat.mul_le_mul_left (fuel U) (Nat.pow_le_pow_left h 2)).trans
    rw [fuel, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem budget_rank {p L U : ℕ} (hp : 16 ≤ p) (hu : 0 < U)
    (hL : p*U*256 ≤ L) :
    p * (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^p⌉₊)^8 ≤ 2^L := by
  have hp' : 0 < p := by omega
  have ht : 2*p*fuel U*2^p ≤ 2^(3*p+U) := by
    calc
      _ ≤ 2^p * 2^p * 2^U * 2^p := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p))
          Nat.lt_two_pow_self.le)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : U/4 ≤ U)))
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hm : max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^p⌉₊ ≤ 2^(3*p+U) := by
    refine max_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ 3*p+U)) ?_
    apply Nat.ceil_le.mpr
    calc
      _ ≤ 2*(p:ℝ)*(fuel U:ℝ)*2^p := by gcongr; linarith
      _ ≤ _ := by exact_mod_cast ht
  apply (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hm 8)).trans
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hpu := Nat.le_mul_of_pos_right p hu
  have hup := Nat.le_mul_of_pos_left U hp'
  omega

private theorem budget_gap {ζ Γ : ℝ} {p U : ℕ} (hz : 0 < ζ) (hz' : ζ ≤ 1/4)
    (hbig : 6 ≤ ζ * p) (hp : 0 < p) (hg : 0 ≤ Γ) (ht : Γ*(p:ℝ)^2 ≤ 2^U) :
    ((1-2*ζ)*Γ)*((p:ℝ)+2) ≤ Γ*((1-ζ)*p) / (1+3*Γ*((1-ζ)*p)/2^U) := by
  let m := (1-ζ)*p
  have hm : 0 ≤ m := mul_nonneg (by linarith) (by positivity)
  have hm' : m ≤ p := mul_le_of_le_one_left (by positivity) (by linarith)
  have hterm : 3*Γ*m/2^U ≤ ζ/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < p)
    calc
      _ ≤ p * (3*Γ*(p:ℝ)) := by gcongr
      _ = 3 * (Γ*(p:ℝ)^2) := by ring
      _ ≤ 3 * 2^U := by gcongr
      _ ≤ p * (ζ/2*2^U) := by
        linarith only [mul_le_mul_of_nonneg_right hbig (by positivity : (0:ℝ) ≤ 2^U)]
  have hpos : 0 ≤ 1-2*ζ := by linarith
  change ((1-2*ζ)*Γ)*((p:ℝ)+2) ≤ Γ*m / (1+3*Γ*m/2^U)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((1-2*ζ)*Γ)*((p:ℝ)+2)*(1+ζ/2) := by gcongr
    _ = Γ * ((1-2*ζ)*(1+ζ/2)*((p:ℝ)+2)) := by ring
    _ ≤ Γ * ((1-3*ζ/2)*((p:ℝ)+2)) := by
      apply mul_le_mul_of_nonneg_left _ hg
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [sq_nonneg ζ]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hg
      unfold m
      linarith only [hz,hbig]

theorem budgets {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1/4) :
    ∀ᶠ p : ℕ in atTop, ∀ L U : ℕ, 16 * bits p ≤ U → p * U * overhead (p*p*L) ≤ L →
    let s := p*p*L
    let Γ := (fuel U : ℝ)
    let m := (1-ζ)*p
    p ≤ s ∧ 2 ≤ Γ ∧ 2*(degree s*U) ≤ order s ∧
    2*volume s p U ≤ L ∧
    p * (max 65536 ⌈2*(p:ℝ)*(Γ-1)*2^p⌉₊)^8 ≤ 2^L ∧
    ((1-2*ζ)*Γ)*(p+2) ≤ Γ*m / (1+3*Γ*m/2^U) := by
  filter_upwards [eventually_ge_atTop (16:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6/ζ))] with p hp hbig L U hU hL
  let s := p*p*L
  have hp' : 0 < p := by omega
  have hu : 0 < U := by have := bits_lower hp'; omega
  have hpos : 0 < overhead s := by unfold overhead SAT.width; positivity
  have hLp := (Nat.mul_pos (Nat.mul_pos hp' hu) hpos).trans_le hL
  have hs : p ≤ s :=
    (Nat.le_mul_of_pos_left _ hp').trans (Nat.le_mul_of_pos_right _ hLp)
  have hw := width_large (hp'.trans_le hs)
  have hwo : SAT.width s ≤ overhead s := Nat.le_self_pow (by decide : 10 ≠ 0) _
  have h256 : p*U*256 ≤ L := (Nat.mul_le_mul_left _ (hw.trans hwo)).trans hL
  have hd : degree s * U ≤ L := by
    calc
      _ ≤ overhead s * U :=
        Nat.mul_le_mul_right _ ((degree_width (hp'.trans_le hs)).trans hwo)
      _ = U * overhead s := mul_comm ..
      _ ≤ p*U*overhead s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hp')
      _ ≤ _ := hL
  have ht : 2 * SAT.width s ^ 7 ≤ overhead s := by
    calc
      _ ≤ SAT.width s * SAT.width s ^ 7 := Nat.mul_le_mul_right _ (by omega)
      _ = SAT.width s ^ 8 := (pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 10)
  have ⟨hg,hf⟩ := budget_fuel hp' hU
  refine ⟨hs, by exact_mod_cast hg, ?_, ?_, budget_rank hp hu h256, ?_⟩
  · apply le_trans _ (order_lower s)
    exact Nat.mul_le_mul (by decide) (hd.trans (Nat.le_mul_of_pos_left L (Nat.mul_pos hp' hp')))
  · calc
      _ = p*U*(2*SAT.width s^7) := by change 2 * volume s p U = _; unfold volume; ring
      _ ≤ p*U*overhead s := Nat.mul_le_mul_left _ ht
      _ ≤ _ := hL
  · exact budget_gap hz hz' ((div_le_iff₀' hz).mp hbig) hp' (by positivity) (by exact_mod_cast hf)

end DirectedSteiner.Lower.Geometry
