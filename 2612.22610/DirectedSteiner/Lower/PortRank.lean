import DirectedSteiner.Models.Expanded
import DirectedSteiner.Lower.Hard

/-! Rank bound for two positive arc costs on the expanded graph.
The affine objective may depend on the input, while the slice and
tree representatives are shared. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower
open Models

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def HasFormulation {X T : Type} (G : Layered X T) (Γ ρ : ℝ) (n E : Type)
    [Fintype n] [AddCommGroup E] [Module ℝ E] :=
  ∃ (L : Mat n →ₗ[ℝ] E) (b : E) (Y : Finset (X × X) → Mat n),
    ∀ w : X × X → ℝ, (∀ e, w e = 1 ∨ w e = Γ) →
    ∃ (f : Mat n →ₗ[ℝ] ℝ) (u : ℝ),
      (∀ A, G.Tree A → G.Spans A → (∀ D ⊆ A, G.Spans D → D = A) →
        (Y A).PosSemidef ∧ L (Y A) = b ∧ f (Y A) + u = ∑ e ∈ A, w e) ∧
      (∀ Z : Mat n, Z.PosSemidef → L Z = b → ∀ q : ℝ,
        (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) → q ≤ ρ * (f Z + u))

namespace Blocks
variable {I n E : Type} [Fintype I] [Fintype n] [AddCommGroup E] [Module ℝ E] {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m Γ ρ : ℝ}

private theorem scaled_slack {p : ℕ} {s c Δ Γ : ℝ} (hs : 0 < s)
    (hp : 0 < (p:ℝ)) (hg : 0 < Γ - 1) :
    (s*p*(Γ-1))⁻¹ * (s*(p + (Γ-1)*c + Δ) - s*(p+2)) =
      c/p - (2-Δ)/((p:ℝ)*(Γ-1)) := by
  field_simp
  ring

theorem port_lower (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hc : ∀ x, 3 ≤ S.count x)
    (hN : Fintype.card I * (max 65536 ⌈2 * (p:ℝ) * (Γ-1) * 2^Fintype.card I⌉₊)^8 ≤ N)
    (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y : Bits (Fin N), Few P (S.negative (fun _ => y)) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C))
    (hΓ : 2 ≤ Γ) (hm : 0 ≤ m) (hr : 0 < ρ)
    (hgap : ρ*(p+2) ≤ Γ*m / (1 + 3*Γ*m/J))
    (Y : HasFormulation P.unitGraph Γ ρ n E) :
    N^d ≤ (Fintype.card n + 1)^20 := by
  obtain ⟨L,b,M,hM⟩ := Y
  let bad (y : Bits (Fin N)) := S.negative (fun _ => y)
  have prices (y : Bits (Fin N)) (e : P.UnitEdge) :
      tariff P (bad y) Γ e = 1 ∨ tariff P (bad y) Γ e = Γ := by
    unfold tariff
    split <;> simp
  choose f u rep bound using fun y => hM (tariff P (bad y) Γ) (prices y)
  choose T Δ ht hs hmin hΔ₀ hΔ₁ hcost using fun e : I ↪ Fin N => expanded H (hw e)
  have hrep (e : I ↪ Fin N) (y : Bits (Fin N)) :=
    rep y (T e) (ht e) (hs e) (hmin e)
  have hscale : 0 < (P.scale:ℝ) := Nat.cast_pos.mpr (Protocol.scale_pos H)
  have hΓ' : 1 ≤ Γ := by linarith
  have lower (y : Bits (Fin N)) (X : Mat n) (hx : X.PosSemidef) (he : L X = b) :
      (P.scale:ℝ) * (p+2) ≤ f y X + u y := by
    apply le_of_mul_le_mul_left _ hr
    apply bound y X hx he
    intro A ok span
    have hspan : P.graph.Spans (P.denormalize A) :=
      fun t => Ports.project_reaches P.graph ok (span t)
    rw [mul_left_comm]
    apply le_trans _ (projected_bill P H hΓ' (bad y) A)
    exact mul_le_mul_of_nonneg_left (hgap.trans
      (sound_fraction H htp (few y) hJ hk hΓ' hm (Ports.projected P.graph) hspan)) hscale.le
  obtain ⟨Q,R,hQ,hR,hval⟩ := factor L b (fun e => M (T e))
    (fun e => (hrep e 0).1) (fun e => (hrep e 0).2.1) f u (fun _ => (P.scale:ℝ)*(p+2)) lower
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr H.stages
  have hg : 0 < Γ-1 := by linarith
  let V (y : Bits (Fin N)) := ((P.scale:ℝ)*p*(Γ-1))⁻¹ • Q y
  have hv (y) : (V y).PosSemidef := (hQ y).smul (by positivity)
  have trace_eq (e : I ↪ Fin N) (y : Bits (Fin N)) :
      (R e * V y).trace = S.slack Γ (Δ e) (y ∘ e) := by
    unfold V
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,trace_mul_comm,hval,(hrep e y).2.2]
    change _ * (bill P (bad y) Γ (T e) - _) = _
    rw [hcost]
    unfold bad
    rw [S.selected_count]
    exact scaled_slack hscale hp hg
  simpa only [Fintype.card_option] using RankBound.power_lower S H.stages hc hd hu hΓ
    hN Δ (fun e => ⟨hΔ₀ e,hΔ₁ e⟩) R V hR hv trace_eq

end Blocks
end DirectedSteiner.Lower
