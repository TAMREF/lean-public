import DirectedSteiner.Lower.PortRank

/-! Nonnegative orthant lifts embed into positive semidefinite lifts
of the same order, preserving the common representatives and objectives. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower

def HasLinearFormulation {X T : Type} (G : Layered X T) (Γ ρ : ℝ) (n E : Type)
    [Fintype n] [AddCommGroup E] [Module ℝ E] :=
  ∃ (L : (n → ℝ) →ₗ[ℝ] E) (b : E) (Y : Finset (X × X) → (n → ℝ)),
    ∀ w : X × X → ℝ, (∀ e, w e = 1 ∨ w e = Γ) →
    ∃ (f : (n → ℝ) →ₗ[ℝ] ℝ) (u : ℝ),
      (∀ A, G.Tree A → G.Spans A → (∀ D ⊆ A, G.Spans D → D = A) →
        0 ≤ Y A ∧ L (Y A) = b ∧ f (Y A) + u = ∑ e ∈ A, w e) ∧
      (∀ Z : (n → ℝ), 0 ≤ Z → L Z = b → ∀ q : ℝ,
        (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) → q ≤ ρ * (f Z + u))



theorem diagonal_lift {X T : Type} {G : Layered X T} {Γ ρ : ℝ} {n E : Type}
    [Fintype n] [AddCommGroup E] [Module ℝ E]
    (H : HasLinearFormulation G Γ ρ n E) : HasFormulation G Γ ρ n E := by
  obtain ⟨L,b,Y,h⟩ := H
  let D := diagLinearMap n ℝ ℝ
  refine ⟨L.comp D,b,fun A => diagonal (Y A),?_⟩
  intro w hw
  obtain ⟨f,u,hA,hZ⟩ := h w hw
  refine ⟨f.comp D,u,?_,?_⟩
  · intro A ht hs hm
    obtain ⟨hp,hb,hc⟩ := hA A ht hs hm
    have he : D (diagonal (Y A)) = Y A := diag_diagonal _
    exact ⟨PosSemidef.diagonal hp,by rw [LinearMap.comp_apply,he,hb],
      by rw [LinearMap.comp_apply,he,hc]⟩
  · intro Z hp hb
    exact hZ (D Z) (fun _ => hp.diag_nonneg) hb

end DirectedSteiner.Lower
