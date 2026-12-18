import DirectedSteiner.Lower.EnvelopeZero
import DirectedSteiner.Lower.PolynomialCircuit

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

/-- A fresh common LP or SDP on each eligible graph, at just the prescribed prices. -/
def FormAt (n S Γ : ℕ) (ρ : ℝ) :=
  ∀ (X T : Type) [Fintype X] [Fintype T] (G : Layered X T),
    Fintype.card X ≤ n → 0 < Fintype.card T →
    (∀ v, G.degree v ≤ 3) → G.Spans G.arcs →
    ∃ (r E : Type) (fr : Fintype r) (a : AddCommGroup E) (m : Module ℝ E),
      letI : Fintype r := fr
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      Fintype.card r ≤ S ∧ (HasFormulation G Γ ρ r E ∨ HasLinearFormulation G Γ ρ r E)

/-- Each budget can have its own circuit. -/
def CircuitAt (n S Γ : ℕ) (ρ : ℝ) :=
  ∀ (X T : Type) [Fintype X] [Fintype T] (G : Layered X T),
    Fintype.card X ≤ n → 0 < Fintype.card T →
    (∀ v, G.degree v ≤ 3) → G.Spans G.arcs →
    ∀ K : ℕ, ∃ (W : Type) (fw : Fintype W) (D : ArcCircuit X W),
      letI : Fintype W := fw
      Fintype.card W ≤ S ∧ DiscountGap G D K Γ ρ

def SavingBound (ψ : ℝ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (S Γ : ℕ) (ε : ℝ),
    0 < ε → ε ≤ 1/4 → 2 ≤ Γ → (Γ:ℝ) ≤ (lg n)^2 →
    (FormAt n S Γ ((1-ε)*Γ) ∨ CircuitAt n S Γ ((1-ε)*Γ)) →
    ε*(lg n)^2 / two (C*ψ (lg n)) ≤ lg (max n S)

end DirectedSteiner.Lower
