import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Section 15. A degree bound on Boolean functions using linear combinations of local functions. Each function of k bits has multilinear degree at most k by expansion in cylinder indicators. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models


abbrev Bits (I : Type) := I → ZMod 2

variable {I : Type}

/-- A real function whose value is determined on the displayed coordinates. -/
def Depends (s : Finset I) (f : Bits I → ℝ) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

inductive Degree (k : ℕ) : (Bits I → ℝ) → Prop
  | localFn {f : Bits I → ℝ} (s : Finset I) (hs : s.card ≤ k) (hf : Depends s f) : Degree k f
  | add {f g : Bits I → ℝ} (hf : Degree k f) (hg : Degree k g) : Degree k (f+g)

variable [Fintype I]

structure Density (D : Bits I → ℝ) (d : ℕ) : Prop where
  norm : ∑ x, D x = (Fintype.card (Bits I) : ℝ)
  bound : ∀ x, |D x| ≤ (2:ℝ)^Fintype.card I
  square : ∀ f, Degree (d/2) f → 0 ≤ ∑ x, D x * f x ^ 2

theorem Density.nonneg {D : Bits I → ℝ} {d : ℕ} (h : Density D d)
    {s : Finset I} (hs : s.card ≤ d/2) {f : Bits I → ℝ} (hf : Depends s f)
    (hid : ∀ x, f x ^ 2 = f x) : 0 ≤ ∑ x, D x * f x := by
  simpa only [hid] using h.square f (.localFn s hs hf)

end DirectedSteiner.Models
