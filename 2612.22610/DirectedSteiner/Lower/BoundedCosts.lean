import DirectedSteiner.Lower.FullRange

/-! Common formulations for all integral prices from zero through M. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower

def BoundedFormulation {X T : Type} (G : Layered X T) (M : ℕ) (ρ : ℝ) (n E : Type)
    [Fintype n] [AddCommGroup E] [Module ℝ E] :=
  ∃ (L : Mat n →ₗ[ℝ] E) (b : E) (Y : Finset (X × X) → Mat n),
    ∀ w : X × X → ℝ, (∀ e, ∃ j : ℕ, j ≤ M ∧ w e = j) →
    ∃ (f : Mat n →ₗ[ℝ] ℝ) (u : ℝ),
      (∀ A, G.Tree A → G.Spans A → (∀ D ⊆ A, G.Spans D → D = A) →
        (Y A).PosSemidef ∧ L (Y A) = b ∧ f (Y A) + u = ∑ e ∈ A, w e) ∧
      (∀ Z : Mat n, Z.PosSemidef → L Z = b → ∀ q : ℝ,
        (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) → q ≤ ρ * (f Z + u))

def BoundedLinearFormulation {X T : Type} (G : Layered X T) (M : ℕ) (ρ : ℝ) (n E : Type)
    [Fintype n] [AddCommGroup E] [Module ℝ E] :=
  ∃ (L : (n → ℝ) →ₗ[ℝ] E) (b : E) (Y : Finset (X × X) → (n → ℝ)),
    ∀ w : X × X → ℝ, (∀ e, ∃ j : ℕ, j ≤ M ∧ w e = j) →
    ∃ (f : (n → ℝ) →ₗ[ℝ] ℝ) (u : ℝ),
      (∀ A, G.Tree A → G.Spans A → (∀ D ⊆ A, G.Spans D → D = A) →
        0 ≤ Y A ∧ L (Y A) = b ∧ f (Y A) + u = ∑ e ∈ A, w e) ∧
      (∀ Z : (n → ℝ), 0 ≤ Z → L Z = b → ∀ q : ℝ,
        (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) → q ≤ ρ * (f Z + u))

theorem bounded_diagonal {X T : Type} {G : Layered X T} {M : ℕ} {ρ : ℝ} {n E : Type}
    [Fintype n] [AddCommGroup E] [Module ℝ E]
    (H : BoundedLinearFormulation G M ρ n E) : BoundedFormulation G M ρ n E := by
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
