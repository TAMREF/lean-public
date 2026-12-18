import DirectedSteiner.Lower.Correlation
import DirectedSteiner.Lower.Slack
import DirectedSteiner.Models.Sound

/-! Sections 15–16. Apply the common formulation to cost-independent
minimal trees of the ordinary graph. Assign each variable a distinct
symbol, and let the same string supply bits to all variables. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models

variable {I n E : Type} [Fintype I] [Fintype n] [AddCommGroup E] [Module ℝ E]
    {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m Γ ρ : ℝ}

set_option maxHeartbeats 1200000

theorem cost_matrix (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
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
    ∃ R : (I ↪ Fin N) → Mat (Option n), ∃ Q : Bits (Fin N) → Mat (Option n),
      (∀ e, (R e).PosSemidef) ∧ (∀ y, (Q y).PosSemidef) ∧
      ∀ e y, (R e * Q y).trace = S.slack Γ 0 (y ∘ e) := by
  choose T ht hs hmin hc _ using fun e : I ↪ Fin N => tree H (hw e)
  have hrep (e : I ↪ Fin N) := rep (T e) (ht e) (hs e) (hmin e)
  have lower (y : Bits (Fin N)) (X : Mat n) (hx : X.PosSemidef) (he : L X = b) :
      (p:ℝ) + 2 ≤ f y X + u y := by
    apply le_of_mul_le_mul_left _ hr
    exact hgap.trans (bound y X hx he _ fun _ ok span =>
      sound_fraction H htp (few y) hJ hk (by linarith) hm ok span)
  obtain ⟨Q, R, hQ, hR, hval⟩ := factor L b (fun e => Y (T e))
    (fun e => (hrep e).1) (fun e => (hrep e).2.1) f u (fun _ => (p:ℝ) + 2) lower
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr H.stages
  have hg : 0 < Γ - 1 := by linarith
  refine ⟨R, fun y => ((p:ℝ)*(Γ-1))⁻¹ • Q y, hR, fun y => (hQ y).smul (by positivity),
    fun e y => ?_⟩
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm, hval, (hrep e).2.2 y, hc,
    S.selected_count, slack]
  change _ = (S.count (readTable e (fun _ => y)) : ℝ) / p - (2-0) / ((p:ℝ)*(Γ-1))
  field_simp
  ring

end DirectedSteiner.Lower.Blocks
