import DirectedSteiner.Lower.Budgets
import DirectedSteiner.Lower.Repeated

/-! All parameters, parity blocks, and tests for the graph family.
The number of tests can grow with the alphabet bit length. No protocol laws are required as input. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open SAT Models Models.Parity.Sparse Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem missed_bound {ζ : ℝ} {b q : ℕ}
    (hb : 4 ≤ b) (hb' : (2:ℝ) ≤ ζ*b) :
    ((9*q/b:ℕ):ℝ) ≤ ζ*((6*q:ℕ):ℝ) := by
  have hm : ((9*q/b:ℕ):ℝ)*b ≤ 9*(q:ℝ) := by exact_mod_cast Nat.div_mul_le_self (9*q) b
  have hp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  apply le_of_mul_le_mul_right _ hp
  push_cast
  linarith only [hm,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg q),Nat.cast_nonneg (α:=ℝ) q]

private theorem same_card_bound {X : Type} {n : ℕ} {i j : Fintype X}
    (h : @Fintype.card X i ≤ n) : @Fintype.card X j ≤ n := by
  rw [Subsingleton.elim j i]
  exact h

theorem repeated_family {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1/4) {b : ℕ}
    (hb : 4 ≤ b) (hb' : (2:ℝ) ≤ ζ*b) :
    ∀ᶠ q : ℕ in atTop, ∀ L U : ℕ, 16 * bits (6*q) ≤ U →
    (6*q) * U * overhead ((6*q)*(6*q)*L) ≤ L →
    let p := 6*q
    let Γ := (fuel U:ℝ)
    let m := (1-ζ)*p
    ∃ (d : ℕ) (S : Blocks (Var q) p d) (D : Design (p*p*L) U)
      (P : Protocol (S.Tuple (2^L)) D.Z D.W D.C (D.A p)),
      2 ≤ p ∧ 2 ≤ Γ ∧ 0 ≤ m ∧ 0 < (1-2*ζ)*Γ ∧
      2 ≤ d ∧ d ≤ Fintype.card (Var q) ∧ q ≤ 4 * scale b * d ∧
      (∀ x, 3 ≤ S.count x) ∧
      Fintype.card (Var q) *
        (max 65536 ⌈2*(p:ℝ)*(Γ-1)*2^Fintype.card (Var q)⌉₊)^8 ≤ 2^L ∧
      P.Laws (1/2^U) (1/2^U) ∧ Truthful P ∧ (∀ x, P.witness (S.history x)) ∧
      (∀ y : Table (Var q) (2^L), Few P (S.negative y) (2^U) m) ∧
      ((2:ℝ)^U ≤ Fintype.card (D.Sinks p)) ∧
      ((1-2*ζ)*Γ)*(p+2) ≤ Γ*m / (1+3*Γ*m/2^U) ∧
      Fintype.card (Protocol.Node (S.Tuple (2^L)) D.Z D.W D.C) ≤ (2^L)^(3*b*5) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Geometry.budgets hz hz')
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (scale b * (16*b)),
    eventually_gt_atTop (0:ℕ)] with q hn hq hpos L U hU hL
  let p := 6*q
  have hp : 0 < p := by unfold p; omega
  have hp₂ : 2 ≤ p := by unfold p; omega
  have hcard : Fintype.card (Var q) = 3*q := by simp [Var]
  have hsmall : Fintype.card (Var q) ≤ p := by rw [hcard]; unfold p; omega
  obtain ⟨hs,hΓ,hd,hv,hthreshold,hgap⟩ := hN p (by unfold p; omega) L U hU hL
  have hposΓ : 0 ≤ (fuel U:ℝ)-1 := by linarith only [hΓ]
  have hrank : Fintype.card (Var q) *
      (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^Fintype.card (Var q)⌉₊)^8 ≤ 2^L := by
    apply le_trans _ hthreshold
    apply Nat.mul_le_mul hsmall
    apply Nat.pow_le_pow_left
    apply max_le_max le_rfl
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hsmall) (by positivity)
  obtain ⟨d,S,hd₀,hd₁,hlin,hvars,hcount,_⟩ := hard_family hb hq
  have hc : p * Fintype.card (Var q) * L ≤ p*p*L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsmall)
  have hu : 0 < U := ((by decide : 0 < 16*2).trans_le
    (Nat.mul_le_mul_left 16 (bits_lower hp))).trans_le hU
  obtain ⟨D⟩ : Nonempty (Design (p*p*L) U) := ⟨SAT.design (hp.trans_le hs) hu hd⟩
  have hall (x) : (1-ζ)*(p:ℝ) ≤ S.count x := by
    have hu : (p:ℝ) ≤ (S.count x:ℝ) + ((9*q/b:ℕ):ℝ) := by exact_mod_cast hcount x
    have hl : ((9*q/b:ℕ):ℝ) ≤ ζ*(p:ℝ) := missed_bound hb hb'
    linarith only [hu,hl]
  have hthree (x) : 3 ≤ S.count x := by
    have := hcount x
    have hdv : 9*q/b ≤ 9*q/4 := Nat.div_le_div_left hb (by decide)
    clear * - this hdv hpos
    omega
  have ha : 1 ≤ 3*b := by clear * - hb; omega
  have hd₂ : 2 ≤ d := by clear * - hb hd₀; omega
  obtain ⟨P,laws,truth,witness,_,sinks,nodes,few⟩ :=
    S.repeated (a:=3*b) D hp hs hc hvars ha hv
  exact ⟨d,S,D,P,hp₂,hΓ,mul_nonneg (by linarith only [hz']) (Nat.cast_nonneg p),
    mul_pos (by linarith only [hz']) (by linarith only [hΓ]),hd₂,hd₁.trans_eq hcard.symm,
    hlin,hthree,hrank,laws,truth,witness,few _ hall,sinks,hgap,same_card_bound nodes⟩

end DirectedSteiner.Lower
