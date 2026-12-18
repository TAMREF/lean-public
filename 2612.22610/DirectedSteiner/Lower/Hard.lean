import DirectedSteiner.Models.Regular
import DirectedSteiner.Lower.Exponent

/-! The regular construction yields matrices of large PSD rank with no
row expansion, pseudodensity, or rank theorem among the hypotheses.
The second theorem applies the same bound to ordinary graph formulations. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower
open Models Models.Parity Models.Parity.Sparse

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

theorem hard_family {q b : ℕ} (hb : 4 ≤ b) (hq : scale b * (16*b) ≤ q) :
    ∃ (d : ℕ) (S : Blocks (Var q) (6*q) d),
      6*b ≤ d ∧ d ≤ 3*q ∧ q ≤ 4 * scale b * d ∧
      (∀ i, (S.vars i).card ≤ 3*b) ∧ (∀ x, 6*q ≤ S.count x + 9*q/b) ∧
      ∀ {N : ℕ} {Γ : ℝ}, 2 ≤ Γ →
      3*q * (max 65536 ⌈2 * ((6*q:ℕ):ℝ) * (Γ-1) * 2^(3*q)⌉₊)^8 ≤ N →
      ∀ Δ : (Var q ↪ Fin N) → ℝ, (∀ e, 0 ≤ Δ e ∧ Δ e ≤ 1) →
      (∀ e y, 1 / (2 * ((6*q:ℕ):ℝ)) ≤ S.slack Γ (Δ e) (y ∘ e) ∧
        S.slack Γ (Δ e) (y ∘ e) ≤ 1) ∧
      ∀ {n : Type} [Fintype n] (R : (Var q ↪ Fin N) → Mat n) (B : Bits (Fin N) → Mat n),
        (∀ e, (R e).PosSemidef) → (∀ y, (B y).PosSemidef) →
        (∀ e y, (R e * B y).trace = S.slack Γ (Δ e) (y ∘ e)) →
        N^q ≤ (Fintype.card n)^(80 * scale b) := by
  have hq' : 0 < q := lt_of_lt_of_le (by unfold scale; positivity) hq
  have hdiv : 9*q/b ≤ 9*q/4 := Nat.div_le_div_left hb (by decide)
  have ha : 9*q/b+1 ≤ 6*q := by omega
  have hbig : 9*q < (9*q/b+1)*b := by
    rw [Nat.mul_comm _ b]
    exact Nat.lt_mul_div_succ (9*q) (by omega : 0 < b)
  obtain ⟨hd, hu, hlin, _, _, S, _, _, hvars, _, _, _, hv, _⟩ :=
    regular_system (by omega : 0 < b) hq ha hbig
  refine ⟨_, S, hd, hu, hlin, hvars, fun x => by have := hv x; omega, ?_⟩
  intro N Γ hg hN Δ hΔ
  have hu' : Fintype.card (Var q) = 3*q := by simp [Var]
  have hc (x) : 3 ≤ S.count x := by have := hv x; omega
  constructor
  · exact fun e y => ((S.correlation e (by omega) hg (hΔ e).1 (hΔ e).2 hc).1 (y ∘ e))
  intro n _ R B hr hB he
  have hl := RankBound.power_lower S (by omega) hc (by omega) (by rw [hu']; exact hu) hg
    (by rw [hu']; exact hN) Δ hΔ R B hr hB he
  have hpos : 0 < N := by
    refine lt_of_lt_of_le ?_ hN
    have : 0 < max 65536 ⌈2 * ((6*q:ℕ):ℝ) * (Γ-1) * 2^(3*q)⌉₊ :=
      lt_of_lt_of_le (by decide : 0 < (65536:ℕ)) (le_max_left ..)
    positivity
  apply (Nat.pow_le_pow_right hpos hlin).trans
  rw [mul_comm (4 * scale b),pow_mul]
  exact (Nat.pow_le_pow_left hl _).trans_eq (by rw [← pow_mul]; congr 1; ring)

namespace Blocks
open Models

variable {I n E : Type} [Fintype I] [Fintype n] [AddCommGroup E] [Module ℝ E]
    {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m Γ ρ : ℝ}

theorem formulation_lower (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hc : ∀ x, 3 ≤ S.count x)
    (hN : Fintype.card I * (max 65536 ⌈2 * (p:ℝ) * (Γ-1) * 2^Fintype.card I⌉₊)^8 ≤ N)
    (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y : Bits (Fin N), Few P (S.negative (fun _ => y)) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C))
    (hΓ : 2 ≤ Γ) (hm : 0 ≤ m) (hr : 0 < ρ)
    (hgap : ρ*(p+2) ≤ Γ*m / (1 + 3*Γ*m/J))
    (L : Mat n →ₗ[ℝ] E) (b : E)
    (Y : Finset (Protocol.Edge (S.Tuple N) Z F C) → Mat n)
    (f : Bits (Fin N) → Mat n →ₗ[ℝ] ℝ) (u : Bits (Fin N) → ℝ)
    (rep : ∀ A, P.graph.Tree A → P.graph.Spans A → (∀ D ⊆ A, P.graph.Spans D → D = A) →
      (Y A).PosSemidef ∧ L (Y A) = b ∧
        ∀ y, f y (Y A) + u y = cost P (S.negative (fun _ => y)) Γ A)
    (bound : ∀ y X, X.PosSemidef → L X = b → ∀ q : ℝ,
      (∀ A, P.graph.Valid A → P.graph.Spans A → q ≤ cost P (S.negative (fun _ => y)) Γ A) →
      q ≤ ρ * (f y X + u y)) :
    N^d ≤ (Fintype.card n + 1)^20 := by
  obtain ⟨R,Q,hR,hQ,he⟩ := S.cost_matrix H hw htp few hJ hk hΓ hm hr hgap L b Y f u rep bound
  simpa only [Fintype.card_option] using RankBound.power_lower S H.stages hc hd hu hΓ
    hN (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) R Q hR hQ he

end Blocks
end DirectedSteiner.Lower
