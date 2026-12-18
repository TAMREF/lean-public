/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for DirectedSteiner. See PROVENANCE.md.
Authors: Samuel Schlesinger
-/

module
public import DirectedSteiner.Lifting.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public section
namespace Cslib.Communication.Lifting
variable {n m : ℕ} {O : Type*}

/-- `n` copies of the index gadget: the `i`-th bit is the bit of Bob's block `y i` at Alice's
pointer `x i`. -/
@[expose] def ind (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) : Fin n → Bool :=
  fun i => y i (x i)

@[simp] theorem ind_apply (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) (i : Fin n) :
    ind x y i = y i (x i) :=
  rfl

/-- The search problem `R` lifted by the index gadget: Alice holds `x`, Bob holds `y`, and `o`
is a correct answer when it answers `R` on `ind x y`. -/
@[expose] def lift (R : (Fin n → Bool) → O → Prop) :
    (Fin n → Fin m) → (Fin n → Fin m → Bool) → O → Prop :=
  fun x y o => R (ind x y) o

end Cslib.Communication.Lifting
