import GroupSteiner.RecursiveSearch.LocalTrace

/-! Solution readout. A printer specifies how to realize the default
and how to read the output of the already defined search. A local
combination must work for every path, independently of the algorithm. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {V E G W : Type} [Fintype G] [DecidableEq G] {P : Params} {s x h : ℕ}

abbrev Meaning (G W : Type) := Finset G → List W → Prop

inductive Pieces (K : E → Meaning G W) : List E → Finset G → List W → Prop
  | nil : Pieces K [] ∅ []
  | cons {e t a b l k} (p : K e a l) (q : Pieces K t b k) :
      Pieces K (e::t) (a ∪ b) (l ++ k)

def emit (empty : E → List W) (reply : Request E G → List W) : Instruction E G → List W :=
  Sum.elim empty reply

omit [Fintype G] in
theorem emitted {F : E → Family G} (K : E → Meaning G W) (O : Oracle P x h F)
    (R : Finset (Request E G)) (empty : E → List W) (reply : Request E G → List W)
    (h₀ : ∀ e, K e ∅ (empty e)) (h₁ : ∀ r ∈ R, K r.edge (O.reply r) (reply r))
    (l : Trail E G) (hl : ∀ r, Sum.inr r ∈ l → r ∈ R) :
    Pieces K (l.map edgeOf) (reports O l) (l.flatMap (emit empty reply)) := by
  induction l with
  | nil => exact .nil
  | cons p l ih =>
    have ht := ih (fun r h => hl r (List.mem_cons_of_mem _ h))
    rw [List.map_cons,reports,List.flatMap_cons]
    apply Pieces.cons _ ht
    cases p with
    | inl e => exact h₀ e
    | inr r => exact h₁ r (hl r List.mem_cons_self)

structure Printer (p : Problem P G s) (K : Meaning G W) where
  blank : {z : List W // K ∅ z}
  play : ∀ (sup : s ≤ P.S) (x : ℕ) (hx : x+A*s ≤ P.L) (active : Finset G),
    {z : List W // K (solve (le_refl (Fintype.card G)) p sup x hx active).report z}

namespace Printer

def leaf {a : Finset G} {K : Meaning G W} (l : List W)
    (ha : ∀ b ⊆ a, K b l) : Printer (P:=P) (s:=s) (.leaf a) K where
  blank := ⟨l,ha _ (empty_subset _)⟩
  play sup x hx active := ⟨l,ha _ ((solve (le_refl (Fintype.card G)) (P:=P) (s:=s)
    (.leaf a) sup x hx active).feasible)⟩

variable [Fintype E] {D : DAG V E} {bd : D.Bounds P h} {fit : h ≤ s}
    {desc : E → Problem P G (s-h)} {K : E → Meaning G W} {goal : Meaning G W}

def node (sub : ∀ e, Printer (desc e) (K e)) (fallback : {z : List W // goal ∅ z})
    (combine : ∀ l a z, D.Path D.source l D.sink → Pieces K l a z → goal a z) :
    Printer (.node D bd fit desc) goal where
  blank := fallback
  play sup x hx active := by
    rw [solve]
    unfold assemble
    dsimp only
    split
    · exact fallback
    · let children := fun e => solve (le_refl (Fintype.card G)) (desc e) ((Nat.sub_le ..).trans sup)
      let O := childOracle fit hx (F:=fun e => (desc e).family) children
      let r := localSolve D O active
      change {z : List W // goal r.groups z}
      by_cases hn : r.groups.Nonempty
      · let l := localTrail O active D
        have hₗ : Follows D O r.calls D.source D.sink r.groups l :=
          local_recorded O active D bd
            ((Nat.add_le_add_left (Nat.mul_le_mul_left _ fit) _).trans hx) hn
        let empty := fun e => (sub e).blank.val
        let response := fun q : Request E G =>
          if q ∈ r.calls then
            ((sub q.edge).play ((Nat.sub_le ..).trans sup) (childParam x h q.len)
              (residual fit hx _) q.active).val
          else empty q.edge
        refine ⟨l.flatMap (emit empty response),combine _ _ _ hₗ.path ?_⟩
        have h₁ (q) (hq : q ∈ r.calls) : K q.edge (O.reply q) (response q) := by
          dsimp only [response]
          rw [ite_eq_left hq]
          exact ((sub q.edge).play _ _ _ _).property
        have ht := emitted K O r.calls empty response (fun e => (sub e).blank.property) h₁ l hₗ.listed
        rw [hₗ.group] at ht
        exact ht
      · rw [not_nonempty_iff_eq_empty.mp hn]
        exact fallback

def read {p : Problem P G P.S} {goal : Meaning G W} (out : Printer p goal) (active : Finset G) :
    {z : List W // goal (search p active).report z} :=
  out.play le_rfl _ (by rw [Params.L,mul_assoc,two_mul]) active

end Printer
end GroupSteiner.Search
