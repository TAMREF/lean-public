import DirectedSteiner.Lower.StageSpaces
import DirectedSteiner.Lower.PadBits

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {L A : Type} [Fact p.Prime]

def Realizes (α u : A → Cube n) (τ : Cube n → Equiv.Perm A)
    (g : L → A → Bool) (p : ℕ) [Fact p.Prime] (k : ℕ) :=
  (∀ i s, u (τ i s) = flips i (α s)) ∧ ∀ f : Cube n → ZMod p,
    ∃ (a : A → ZMod p) (r : Cube n × A → ZMod p), r ∈ rest n p g k ∧
      ∀ i s, f i = a (τ i s) + r (flips i (α s),s)

theorem extend_perm (α : A → Cube n) (τ : Cube n → Equiv.Perm A)
    (g : L → A → Bool) (i : Cube n) :
    ∃ σ : Equiv.Perm (A × Fresh n p L), ∀ s,
      σ s = (τ i s.1, expose (flips i (α s.1)) s.2 (fun l => g l s.1)) := by
  let offset (a : A) : Fresh n p L :=
    fun j l => sg (flips i (α a) j) * bitVal (g l a)
  let f (s : A × Fresh n p L) := (τ i s.1,s.2 + offset s.1)
  let inv (s : A × Fresh n p L) := ((τ i).symm s.1,s.2 - offset ((τ i).symm s.1))
  have hl : Function.LeftInverse inv f := by
    intro s
    simp [f,inv]
  have hr : Function.RightInverse inv f := by
    intro s
    simp [f,inv]
  exact ⟨⟨f,inv,hl,hr⟩,fun _ => rfl⟩

end DirectedSteiner.Fixed.Odd.Construction
