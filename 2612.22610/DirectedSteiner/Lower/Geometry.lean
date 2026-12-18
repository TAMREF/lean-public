import DirectedSteiner.Lower.Hard
import DirectedSteiner.Tradeoff.Attempt

/-! Parameters for a graph on a polynomial number of vertices in
the symbol alphabet. The charges include the port expansion. -/
noncomputable section
open Filter
namespace DirectedSteiner.Lower.Geometry
open SAT

set_option maxHeartbeats 3000000

def fuel (p : ℕ) : ℕ := 2^(p/4)

private theorem size_bounds {p L : ℕ} (hp : 0 < p) (hL : p^4 ≤ L)
    (hsmall : (overhead (p*p*L) : ℝ) ≤ (↑(p*p*L:ℕ) : ℝ)^((1:ℝ)/8)) :
    2*(degree (p*p*L)*p) ≤ order (p*p*L) ∧ 2*volume (p*p*L) p p ≤ L := by
  let s := p*p*L
  have hLp : 0 < L := (pow_pos hp 4).trans_le hL
  have hs : 0 < s := by unfold s; positivity
  have h8 : overhead s ^ 8 ≤ s := by
    have h := pow_le_pow_left₀ (by positivity) hsmall 8
    rw [← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact_mod_cast h
  have h4 : overhead s ^ 4 ≤ L := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul, sq L]
    exact h8.trans (Nat.mul_le_mul_right _
      (by rw [← sq]; exact (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)).trans hL))
  have hw := width_large hs
  have hdegree : degree s ≤ L :=
    (degree_width hs).trans ((Nat.le_self_pow (by decide : 10 ≠ 0) (SAT.width s)).trans
      ((Nat.le_self_pow (by decide : 4 ≠ 0) (overhead s)).trans h4))
  have ht : 2 * SAT.width s ^ 7 ≤ overhead s := by
    calc
      _ ≤ SAT.width s * SAT.width s ^ 7 := Nat.mul_le_mul_right _ (by omega)
      _ = SAT.width s ^ 8 := (pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 10)
  constructor
  · apply le_trans _ (order_lower s)
    calc
      _ ≤ 2 * (L*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdegree)
      _ = 2 * (p*L) := by rw [mul_comm L]
      _ ≤ 4 * (p*p*L) := Nat.mul_le_mul (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hp))
  · calc
      _ = p*p*(2 * SAT.width s ^ 7) := by change 2 * volume s p p = _; unfold volume; ring
      _ ≤ p*p*overhead s := Nat.mul_le_mul_left _ ht
      _ ≤ L := by
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
        rw [mul_pow, ← sq p, ← pow_mul, sq L]
        exact Nat.mul_le_mul hL ((Nat.le_self_pow (by decide : 2 ≠ 0)
          (overhead s ^ 2)).trans (by rw [← pow_mul]; exact h4))

private theorem fuel_estimate {p : ℕ} (hp : 16 ≤ p) :
    2 ≤ fuel p ∧ fuel p * p^2 ≤ 2^p := by
  have h : p ≤ 2^(2 + p/4) := by
    rw [pow_add]
    have hx : p/4 < 2^(p/4) := Nat.lt_two_pow_self
    omega
  constructor
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p/4)
  · apply (Nat.mul_le_mul_left (fuel p) (Nat.pow_le_pow_left h 2)).trans
    rw [fuel, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem rank_threshold {p L : ℕ} (hp : 16 ≤ p) (hL : p^4 ≤ L) :
    p * (max 65536 ⌈2*(p:ℝ)*((fuel p:ℝ)-1)*2^p⌉₊)^8 ≤ 2^L := by
  have hp' : 0 < p := by omega
  have ht : 2*p*fuel p*2^p ≤ 2^(4*p) := by
    calc
      _ ≤ 2^p * 2^p * 2^p * 2^p := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p))
          Nat.lt_two_pow_self.le)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p/4 ≤ p)))
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hm : max 65536 ⌈2*(p:ℝ)*((fuel p:ℝ)-1)*2^p⌉₊ ≤ 2^(4*p) := by
    refine max_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ 4*p)) ?_
    apply Nat.ceil_le.mpr
    calc
      _ ≤ 2*(p:ℝ)*(fuel p:ℝ)*2^p := by gcongr; linarith
      _ ≤ _ := by exact_mod_cast ht
  apply (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hm 8)).trans
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ hL
  have h33 : 33 ≤ p^3 := le_trans (by decide : 33 ≤ 16^3) (Nat.pow_le_pow_left hp 3)
  rw [pow_succ]
  exact le_trans (by omega : p + 4*p*8 ≤ 33*p) (Nat.mul_le_mul_right _ h33)

private theorem gap_bound {ζ Γ : ℝ} {p : ℕ} (hz : 0 < ζ) (hz' : ζ ≤ 1/4)
    (hbig : 6 ≤ ζ * p) (hp : 0 < p) (hg : 0 ≤ Γ) (ht : Γ*(p:ℝ)^2 ≤ 2^p) :
    ((1-2*ζ)*Γ)*((p:ℝ)+2) ≤ Γ*((1-ζ)*p) / (1+3*Γ*((1-ζ)*p)/2^p) := by
  let m := (1-ζ)*p
  have hm : 0 ≤ m := mul_nonneg (by linarith) (by positivity)
  have hm' : m ≤ p := mul_le_of_le_one_left (by positivity) (by linarith)
  have hterm : 3*Γ*m/2^p ≤ ζ/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < p)
    calc
      _ ≤ p * (3*Γ*(p:ℝ)) := by gcongr
      _ = 3 * (Γ*(p:ℝ)^2) := by ring
      _ ≤ 3 * 2^p := by gcongr
      _ ≤ p * (ζ/2*2^p) := by
        linarith only [mul_le_mul_of_nonneg_right hbig (by positivity : (0:ℝ) ≤ 2^p)]
  have hpos : 0 ≤ 1-2*ζ := by linarith
  change ((1-2*ζ)*Γ)*((p:ℝ)+2) ≤ Γ*m / (1+3*Γ*m/2^p)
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

theorem parameters {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1/4) :
    ∀ᶠ p : ℕ in atTop, ∀ L : ℕ, p^4 ≤ L →
    let s := p*p*L
    let Γ := (fuel p : ℝ)
    let m := (1-ζ)*p
    p ≤ s ∧ 2 ≤ Γ ∧ 2*(degree s*p) ≤ order s ∧
    2*volume s p p ≤ L ∧
    p * (max 65536 ⌈2*(p:ℝ)*(Γ-1)*2^p⌉₊)^8 ≤ 2^L ∧
    ((1-2*ζ)*Γ)*(p+2) ≤ Γ*m / (1+3*Γ*m/2^p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (subpolynomial (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop (16:ℕ), eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6/ζ))] with p hp hNp hbig L hL
  have hp' : 0 < p := by omega
  have hLp : 0 < L := (pow_pos hp' 4).trans_le hL
  have hs : p ≤ p*p*L :=
    (Nat.le_mul_of_pos_left _ hp').trans (Nat.le_mul_of_pos_right _ hLp)
  have ⟨hd,hv⟩ := size_bounds hp' hL (hN _ (hNp.trans hs))
  have ⟨hg,ht⟩ := fuel_estimate hp
  refine ⟨hs, by exact_mod_cast hg, hd, hv, rank_threshold hp hL, ?_⟩
  exact gap_bound hz hz' ((div_le_iff₀' hz).mp hbig) hp' (by positivity) (by exact_mod_cast ht)

end DirectedSteiner.Lower.Geometry
