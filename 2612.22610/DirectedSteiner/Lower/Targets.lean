import DirectedSteiner.Lower.ArcDiscount
import DirectedSteiner.Lower.ArcOptional
import DirectedSteiner.Lower.Subdivision

/-! Section 15. Common constants, all integer prices, and both height variants. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

def HardPrices {X T : Type} [Fintype X] (G : Layered X T) (M p g C : ℕ) :=
  ∀ ρ : ℝ, 1 ≤ ρ → ρ^(C*p*g) ≤ Fintype.card X →
    ∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
    (BoundedFormulation G M ρ r E ∨ BoundedLinearFormulation G M ρ r E) →
    (Fintype.card X)^p ≤ (Fintype.card r)^C

def Heights (p g L C : ℕ) :=
  ∀ binary : Bool,
    ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T) (M : ℕ),
      letI : Fintype X := fx
      letI : Fintype T := ft
      2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^C ∧ G.Spans G.arcs ∧
      1 ≤ M ∧ M ≤ (Fintype.card X)^C ∧
      (if binary then M = 1 ∧ G.height ≤ (Fintype.card X)^C else G.height = 2*p+1) ∧
      HardPrices G M p g C

def BothInputs (ξ : ℝ) (p g L C : ℕ) :=
  ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T)
    (K : ℕ) (O : Finset (X × X)),
    letI : Fintype X := fx
    letI : Fintype T := ft
    2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^C ∧
    (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧ 0 < K ∧
    O ⊆ G.arcs ∧ G.Spans (G.arcs \ O) ∧
    (∀ Γ : ℕ, 2 ≤ Γ → Γ^(C*p*g) ≤ Fintype.card X →
      (∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        (HasFormulation G Γ ((1-ξ)*Γ) r E ∨ HasLinearFormulation G Γ ((1-ξ)*Γ) r E) →
        (Fintype.card X)^p ≤ (Fintype.card r)^C) ∧
      ∀ (W : Type) [Fintype W] (D : ArcCircuit X W),
        DiscountGap G D K Γ ((1-ξ)*Γ) → (Fintype.card X)^p ≤ (Fintype.card W)^C) ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ρ^(C*p*g) ≤ Fintype.card X →
      ∀ (W : Type) [Fintype W] (D : ArcCircuit X W),
        OptionalGap G O D K ρ → (Fintype.card X)^p ≤ (Fintype.card W)^C

end DirectedSteiner.Lower
