import DirectedSteiner.Rounding.Linear
import DirectedSteiner.Rounding.Size
import DirectedSteiner.Lower.PathSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def mix (w f : I → ℝ) := ∑ i, w i * f i
def blend (w : I → ℝ) (f : I → Vector V) : Vector V := fun e => mix w (fun i => f i e)

def Tests (n : ℕ) (P : (I → ℝ) → Prop) :=
  ∃ R : Finset (I → ℝ), R.card ≤ n ∧ (∀ f ∈ R, ∀ i, 0 ≤ f i) ∧
    ∀ w, (∑ i, w i) = 1 → (∀ f ∈ R, 0 ≤ mix w f) → P w

def Represents (G : Net V) (n : ℕ) (P : Vector V → Prop) :=
  ∃ (J E : Type) (f : Fintype J) (a : AddCommGroup E) (m : Module ℝ E),
    letI : Fintype J := f
    letI : AddCommGroup E := a
    letI : Module ℝ E := m
    Fintype.card J ≤ n ∧
    ∃ (L : (J → ℝ) →ₗ[ℝ] E) (b : E) (Y : Arcs V → J → ℝ)
      (π : (J → ℝ) →ₗ[ℝ] Vector V),
      (∀ A, G.Feasible A → 0 ≤ Y A ∧ L (Y A) = b ∧ π (Y A) = incidence A) ∧
      ∀ z, 0 ≤ z → L z = b → P (π z)

def combo (w : I → ℝ) (C : I → Copy V) : Copy V where
  cap p := mix w fun i => (C i).cap p
  mass p t := mix w fun i => (C i).mass p t
  flow p := blend w fun i => (C i).flow p

def combineRows (w : I → ℝ) (a : I → Endpoint.Point V) : Endpoint.Point V :=
  fun p => ⟨mix w (fun i => (a i p).cap),fun t => mix w (fun i => (a i p).mass t),
    blend w fun i => (a i p).flow⟩


end DirectedSteiner.Rounding.FiniteLP
