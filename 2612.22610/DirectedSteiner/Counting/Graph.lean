import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Simple layered networks

An arc is an ordered pair, so a test with several successful responses
still gives just one arc. An integer price is shared by all arcs of the
same transition. We keep the original normalization as a separate factor.
-/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner

variable {X T : Type}

inductive Reach (r : X) (A : Finset (X × X)) : X → Prop
  | root : Reach r A r
  | step {u v} : Reach r A u → (u,v) ∈ A → Reach r A v

theorem Reach.mono {r v : X} {A B : Finset (X × X)} (h : Reach r A v) (hs : A ⊆ B) :
    Reach r B v := by
  induction h with
  | root => exact .root
  | step _ he ih => exact .step ih (hs he)

theorem Reach.last {r v : X} {A : Finset (X × X)} (h : Reach r A v) (hne : v ≠ r) :
    ∃ u, Reach r A u ∧ (u,v) ∈ A := by
  cases h with
  | root => exact (hne rfl).elim
  | step h e => exact ⟨_,h,e⟩

def UniqueParents (A : Finset (X × X)) :=
  ∀ ⦃u v w⦄, (u,w) ∈ A → (v,w) ∈ A → u = v

structure Layered (X T : Type) where
  root : X
  term : T ↪ X
  height : ℕ
  rank : X → ℕ
  link : X → X → Prop
  price : ℕ → ℕ
  start : rank root = 0
  finish : ∀ t, rank (term t) = height
  last : ∀ x, rank x ≤ height
  up : ∀ {u v}, link u v → rank v = rank u + 1

namespace Layered
variable (G : Layered X T) {A B : Finset (X × X)}

def Valid (A : Finset (X × X)) := ∀ ⦃u v⦄, (u,v) ∈ A → G.link u v

theorem Valid.subset {G : Layered X T} (h : G.Valid A) (hs : B ⊆ A) :
    G.Valid B := fun _ _ he => h (hs he)

def cost (A : Finset (X × X)) := ∑ e ∈ A, G.price (G.rank e.1)

theorem monotone (hs : B ⊆ A) : G.cost B ≤ G.cost A := sum_le_sum_of_subset hs

def reached [Fintype T] (A : Finset (X × X)) := univ.filter (fun t => Reach G.root A (G.term t))

@[simp] theorem mem_reached [Fintype T] {t : T} :
    t ∈ G.reached A ↔ Reach G.root A (G.term t) := by simp [reached]

def Spans (A : Finset (X × X)) := ∀ t, Reach G.root A (G.term t)

def Tree (A : Finset (X × X)) :=
  G.Valid A ∧ UniqueParents A ∧ ∀ ⦃u v⦄, (u,v) ∈ A → Reach G.root A u

theorem spans_iff [Fintype T] : G.Spans A ↔ G.reached A = univ := by
  simp [Spans,eq_univ_iff_forall]

/-- Arbitrary choices of reachable predecessor work, including at terminals.
The resulting subgraph has exactly the same reachable vertices. -/
theorem prune (ok : G.Valid A) :
    ∃ B ⊆ A, G.Tree B ∧ ∀ v, Reach G.root B v ↔ Reach G.root A v := by
  let p (v : X) := Reach G.root A v ∧ v ≠ G.root
  have ex (v : X) (h : p v) := h.1.last h.2
  let pred (v : X) := if h : p v then (ex v h).choose else G.root
  have good (v : X) (h : p v) :
      Reach G.root A (pred v) ∧ (pred v,v) ∈ A := by
    rw [show pred v = _ from dite_eq_left h]
    exact (ex v h).choose_spec
  let B := A.filter (fun e => p e.2 ∧ pred e.2 = e.1)
  have sub : B ⊆ A := filter_subset _ _
  have same (v : X) : Reach G.root B v ↔ Reach G.root A v := by
    refine ⟨fun h => h.mono sub, ?_⟩
    suffices ∀ n, ∀ x, G.rank x < n → Reach G.root A x → Reach G.root B x from
      this _ v (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro x h; omega
    | succ n ih =>
      intro x hx hr
      by_cases he : x = G.root
      · rw [he]; exact .root
      have hp : p x := ⟨hr,he⟩
      obtain ⟨h₁,h₂⟩ := good x hp
      have := G.up (ok h₂)
      exact .step (ih _ (by omega) h₁) (mem_filter.mpr ⟨h₂,hp,rfl⟩)
  refine ⟨B,sub,⟨ok.subset sub,?_,?_⟩,same⟩
  · intro u v w h k
    exact (mem_filter.mp h).2.2.symm.trans (mem_filter.mp k).2.2
  · intro u v h
    obtain ⟨_,hp,he⟩ := mem_filter.mp h
    change pred v = u at he
    rw [same,← he]
    exact (good v hp).1

def arcs [Fintype X] := univ.filter (fun e : X × X => G.link e.1 e.2)

@[simp] theorem mem_arcs [Fintype X] {u v : X} :
    (u,v) ∈ G.arcs ↔ G.link u v := by simp [arcs]

theorem valid_iff [Fintype X] : G.Valid A ↔ A ⊆ G.arcs := by
  constructor
  · rintro h ⟨x,y⟩ he
    exact G.mem_arcs.mpr (h he)
  · exact fun h _ _ he => G.mem_arcs.mp (h he)

def degree [Fintype X] (x : X) :=
  (G.arcs.filter (fun e => e.1 = x ∨ e.2 = x)).card

def fraction [Fintype T] (A : Finset (X × X)) : ℝ :=
  ((G.reached A).card : ℝ) / Fintype.card T

theorem full [Fintype T] [Nonempty T] (h : G.Spans A) : G.fraction A = 1 := by
  rw [fraction,G.spans_iff.mp h,card_univ,div_self (by positivity)]

end Layered
end DirectedSteiner
