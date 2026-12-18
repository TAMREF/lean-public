import GroupSteiner.Main.Polynomial
import GroupSteiner.Main.Examples

/-!
# Undirected Group Steiner Tree

Theorem 1.1 in the finite comparison model of Sections 3–7. Each
candidate is a tree in the original edge set. The cost inequality holds
against every feasible tree, hence against an optimum, even of cost zero.
The work polynomial counts the scans specified in Main/Meter. The bounds
on integer operands are in Main/Size, Main/Comparisons and Main/Polynomial.
-/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] [DecidableEq G]

theorem thm_main (I : Instance V E G) :
    I.integral.sites ≤ workPolynomial.eval I.size ∧
    (I.solve = none ↔ ¬∃ S, I.feasible S) ∧
    ∀ T, I.solve = some T → I.feasible T ∧ ∀ S, I.feasible S →
      (I.value T:ℝ) ≤ approxConstant * logFactor (Fintype.card V) * logFactor (Fintype.card G) *
        (I.value S:ℝ) :=
  ⟨I.work,I.none_iff,fun _ h => I.approximation h⟩

end GroupSteiner
