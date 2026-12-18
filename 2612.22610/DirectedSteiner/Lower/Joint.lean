import DirectedSteiner.Lower.Targets

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Geometry

def Joint (ξ : ℝ) (p L U k H : ℕ) :=
  ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T)
    (K : ℕ) (O : Finset (X × X)),
    letI : Fintype X := fx
    letI : Fintype T := ft
    2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^k ∧
    0 < Fintype.card T ∧ Fintype.card T ≤ 2^H ∧
    (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧ 0 < K ∧
    O ⊆ G.arcs ∧ G.Spans (G.arcs \ O) ∧
    (∀ Γ : ℕ, 2 ≤ Γ → Γ ≤ fuel U →
      (∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        (HasFormulation G Γ ((1-ξ)*Γ) r E ∨ HasLinearFormulation G Γ ((1-ξ)*Γ) r E) →
        (Fintype.card X)^p ≤ (Fintype.card r)^k) ∧
      ∀ (W : Type) [Fintype W] (D : ArcCircuit X W),
        DiscountGap G D K Γ ((1-ξ)*Γ) → (Fintype.card X)^p ≤ (Fintype.card W)^k) ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ (fuel U:ℝ)/2 →
      ∀ (W : Type) [Fintype W] (D : ArcCircuit X W),
        OptionalGap G O D K ρ → (Fintype.card X)^p ≤ (Fintype.card W)^k

def Plain (p L U k : ℕ) :=
  ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T) (M : ℕ),
    letI : Fintype X := fx
    letI : Fintype T := ft
    2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^k ∧
    1 ≤ M ∧ M ≤ (2^L)^k ∧ G.height = 2*p+1 ∧ G.Spans G.arcs ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ (fuel U:ℝ)/2 →
      ∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        BoundedFormulation G M ρ r E → (2^L)^p ≤ (Fintype.card r)^k

end DirectedSteiner.Lower
