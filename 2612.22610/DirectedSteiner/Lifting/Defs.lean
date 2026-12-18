/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for DirectedSteiner. See PROVENANCE.md.
Authors: Karn Seth
-/

module
public import DirectedSteiner.Lifting.Gadget
public import Mathlib.Order.Prod.Lex.Basic
public section
namespace Cslib.Communication.Lifting
/-- A binary **triangle-DAG** with `s` topologically ordered nodes refuting a search problem `R` on
`X × Y`: each node `v` represents `{ (x, y) | aliceWeight v x < bobWeight v y }`, the root covers
`X × Y`, and every node is either a leaf labelled by a valid answer `o` on its triangle or covered
by the union of two earlier nodes `i₁, i₂ < v`. -/
structure TriangleDag {X Y O : Type*} (R : X → Y → O → Prop) (s : ℕ) where
  /-- Alice's integer weight function at each node. -/
  aliceWeight : Fin s → X → ℤ
  /-- Bob's integer weight function at each node. -/
  bobWeight : Fin s → Y → ℤ
  /-- Root node covering all input pairs `X × Y`. -/
  root : Fin s
  /-- Every `(x, y)` lies in the root triangle. -/
  rootUniv : ∀ x y, aliceWeight root x < bobWeight root y
  /-- Each node either solves `R` with a fixed answer `o` on its triangle, or is covered by two
  earlier nodes `i₁, i₂ < v`. -/
  step : ∀ v : Fin s,
    (∃ o : O, ∀ x y, aliceWeight v x < bobWeight v y → R x y o) ∨
      ∃ i₁ i₂ : Fin v.val, ∀ x y,
        aliceWeight v x < bobWeight v y →
          aliceWeight (Fin.castLE v.isLt.le i₁) x < bobWeight (Fin.castLE v.isLt.le i₁) y ∨
            aliceWeight (Fin.castLE v.isLt.le i₂) x < bobWeight (Fin.castLE v.isLt.le i₂) y

end Cslib.Communication.Lifting
