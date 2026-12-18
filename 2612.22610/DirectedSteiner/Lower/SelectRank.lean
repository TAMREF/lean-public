import DirectedSteiner.Lower.Dialogue

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models

variable {I r E : Type} [Fintype I] [Fintype r] [AddCommGroup E] [Module ℝ E]
    {p d N b M : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m Γ ρ : ℝ}

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem scaled_selection {p : ℕ} {s c Δ γ : ℝ} (hs : 0 < s)
    (hp : 0 < (p:ℝ)) (hg : 0 < γ - 1) :
    (s*p*(γ-1))⁻¹ * (s*(p + (γ-1)*c + Δ) - s*(p+2)) =
      c/p - (2-Δ)/((p:ℝ)*(γ-1)) := by
  field_simp
  ring

theorem select_rank (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hc : ∀ x, 3 ≤ S.count x)
    (hM : Fintype.card I * (max 65536 ⌈2 * (p:ℝ) * (Γ-1) * 2^Fintype.card I⌉₊)^8 ≤ M)
    (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y : Strings N, Few P (S.negative (fun _ => y)) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C))
    (hΓ : 2 ≤ Γ) (hm : 0 ≤ m) (hr : 0 < ρ)
    (hgap : ρ*(p+2) ≤ Γ*m / (1 + 3*Γ*m/J))
    {ok : (P.UnitEdge → ℝ) → Prop} (scheme : Selects P.unitGraph ok ρ b r E)
    (inc : Fin M ↪ Fin N) (ext : Strings M → Strings N)
    (he : ∀ y i, ext y (inc i) = y i)
    (hs : ∀ y, ok (tariff P (S.negative (fun _ => ext y)) Γ)) :
    M^d ≤ (2^b * (Fintype.card r + 1))^20 := by
  let bad (y : Strings M) := S.negative (fun _ => ext y)
  let w (y : Strings M) := tariff P (bad y) Γ
  choose T Δ ht hspan hmin hΔ₀ hΔ₁ hcost using fun e : I ↪ Fin M =>
    expanded H (hw (inc ∘ e))
  have hscale : 0 < (P.scale:ℝ) := Nat.cast_pos.mpr (Protocol.scale_pos H)
  have hΓ' : 1 ≤ Γ := by linarith
  have lower (y : Strings M) (A : Finset P.UnitEdge) (hv : P.unitGraph.Valid A)
      (ha : P.unitGraph.Spans A) :
      ρ * ((P.scale:ℝ) * (p+2)) ≤ ∑ e ∈ A, w y e := by
    have hp : P.graph.Spans (P.denormalize A) :=
      fun t => Ports.project_reaches P.graph hv (ha t)
    rw [mul_left_comm]
    apply le_trans _ (projected_bill P H hΓ' (bad y) A)
    exact mul_le_mul_of_nonneg_left (hgap.trans
      (sound_fraction H htp (few (ext y)) hJ hk hΓ' hm (Ports.projected P.graph) hp)) hscale.le
  obtain ⟨Q,R,hQ,hR,hval⟩ := select_factor hr scheme w T (fun _ => (P.scale:ℝ)*(p+2))
    hs (fun e => ⟨ht e,hspan e,hmin e⟩) lower
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr H.stages
  have hg : 0 < Γ-1 := by linarith
  let V (y : Strings M) := ((P.scale:ℝ)*p*(Γ-1))⁻¹ • Q y
  have hv (y) : (V y).PosSemidef := (hQ y).smul (by positivity)
  have trace_eq (e : I ↪ Fin M) (y : Strings M) :
      (R e * V y).trace = S.slack Γ (Δ e) (y ∘ e) := by
    unfold V
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,trace_mul_comm,hval]
    change _ * (bill P (bad y) Γ (T e) - _) = _
    rw [hcost]
    have himpl : readTable (inc ∘ e) (fun _ => ext y) = y ∘ e :=
      funext fun i => he y (e i)
    unfold bad
    rw [S.selected_count,himpl]
    exact scaled_selection hscale hp hg
  have rank := RankBound.power_lower S H.stages hc hd hu hΓ hM Δ
    (fun e => ⟨hΔ₀ e,hΔ₁ e⟩) R V hR hv trace_eq
  rw [Fintype.card_prod,Fintype.card_option,show Fintype.card (Transcript b) = 2^b by
    simp [Transcript], Nat.mul_comm] at rank
  exact rank

end DirectedSteiner.Lower.Blocks
