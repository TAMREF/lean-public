import GroupSteiner.RecursiveSearch.DAG

/-! The index is the remaining descent allowance. Child descriptions are
functions of the arc, so a call does not enumerate the recursive problem. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

inductive Problem (P : Params) (G : Type) : ℕ → Type 1
  | leaf {s : ℕ} (available : Finset G) : Problem P G s
  | node {s h : ℕ} {V E : Type} [Fintype E]
      (D : DAG V E) (bd : D.Bounds P h) (fits : h ≤ s)
      (desc : E → Problem P G (s-h)) : Problem P G s

namespace Problem
variable {P : Params} {G : Type} [DecidableEq G] {s : ℕ}

def family : {s : ℕ} → Problem P G s → Family G
  | _, .leaf a => terminal a
  | _, @Problem.node _ _ _ _ _ _ _ D bd _ desc => nodeFamily D (fun e => family (desc e)) bd.path

theorem empty (d : Problem P G s) : d.family.can ∅ := d.family.empty

theorem leaf_iff {a g : Finset G} :
    (leaf (P:=P) (s:=s) a).family.can g ↔ g ⊆ a := Iff.rfl

theorem node_iff {V E : Type} [Fintype E] {h : ℕ}
    {D : DAG V E} {bd : D.Bounds P h} {fits : h ≤ s}
    {desc : E → Problem P G (s-h)} {g : Finset G} :
    (node D bd fits desc).family.can g ↔ Solution D (fun e => (desc e).family) g :=
  Iff.rfl

end Problem
end GroupSteiner.Search
