import DirectedSteiner.Counting.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A complete chain pays the scaled price of its arc. The total
padding, including all port paths, is at most one scaling factor. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Ports

variable {X T : Type} [Fintype X]

variable (G : Layered X T)

def lines := (univ : Finset X).biUnion fun x => univ.image (line G x)

def chain (e : X × X) := (range (len G e+1)).image (unit G e)

def bundles (A : Finset (X × X)) := A.biUnion (chain G)

def expand (A : Finset (X × X)) := lines G ∪ bundles G A

def project (D : Finset (Wire G)) := G.arcs.filter fun e => chain G e ⊆ D

variable {A : Finset (X × X)} {D : Finset (Wire G)}

theorem projected : G.Valid (project G D) := G.valid_iff.mpr (filter_subset _ _)

theorem chain_size (e : X × X) : (chain G e).card = len G e+1 := by
  unfold chain
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  exact (point_unique G (mem_range.mp hi).le (mem_range.mp hj).le (congrArg Prod.fst he)).2

theorem disjoint (A : Finset (X × X)) : (A : Set (X × X)).PairwiseDisjoint (chain G) := by
  intro e _ f _ hne
  apply disjoint_left.mpr
  intro a he hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,heq⟩ := mem_image.mp hf
  exact hne (point_unique G (mem_range.mp hi).le (mem_range.mp hj).le
    (congrArg Prod.fst heq.symm)).1

theorem bundles_bill (A : Finset (X × X)) :
    (bundles G A).card = (∑ e ∈ A, (padding e + 1)) + factor (n X)*G.cost A := by
  rw [bundles,card_biUnion (disjoint G A),Layered.cost,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [chain_size,len]
  omega

theorem project_cost (D : Finset (Wire G)) :
    factor (n X)*G.cost (project G D) ≤ D.card := by
  have hs : bundles G (project G D) ⊆ D := by
    intro a ha
    obtain ⟨e,he,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp he).2 h
  have hc := card_le_card hs
  rw [bundles_bill] at hc
  exact (Nat.le_add_left _ _).trans hc

theorem lines_size : (lines G).card ≤ n X * (2*n X + 1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : X, (2*n X+1) :=
      sum_le_sum fun _ _ => card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

theorem expand_cost (A : Finset (X × X)) :
    (expand G A).card ≤ factor (n X) * G.cost A + factor (n X) := by
  have hpad : ∑ e ∈ A, (padding e+1) ≤ n X ^ 2 * (2*n X+1) := by
    calc
      _ ≤ ∑ _ ∈ A, (2*n X+1) := by
        apply sum_le_sum
        intro e _
        have := id_lt e.1
        unfold padding; omega
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        apply Nat.mul_le_mul_right
        exact (card_le_univ _).trans_eq (by rw [Fintype.card_prod,sq])
  apply (card_union_le _ _).trans
  rw [bundles_bill]
  apply (Nat.add_le_add (lines_size G) (Nat.add_le_add_right hpad _)).trans_eq
  generalize G.cost A = u
  unfold factor
  ring

theorem expand_valid (ok : G.Valid A) : (graph G).Valid (expand G A) := by
  intro p q hh
  rcases mem_union.mp hh with hl|hb
  · obtain ⟨x,_,j,hj,he⟩ := (show ∃ x ∈ (univ : Finset X), ∃ j ∈ univ,
      line G x j = (p,q) by simpa only [lines,mem_biUnion,mem_image] using hl)
    exact Or.inl ⟨x,j,he.symm⟩
  · obtain ⟨⟨x,y⟩,he,h⟩ := mem_biUnion.mp hb
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h
    exact Or.inr ⟨(x,y),j,ok he,Nat.le_of_lt_succ (mem_range.mp hj),hj'.symm⟩

def sizeBound (N : ℕ) := N * (2*N+2) + N^2 * (2*N + factor N * N)

theorem vertices (cheap : ∀ j, G.price j ≤ n X) :
    Fintype.card (Vertex G) ≤ sizeBound (n X) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,sizeBound]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : X × X, (2*n X + factor (n X)*n X) := by
      apply sum_le_sum
      intro e _
      rw [Fintype.card_fin,len]
      exact Nat.add_le_add (by have := id_lt e.1; unfold padding; omega)
        (Nat.mul_le_mul_left _ (cheap _))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul,sq]

theorem arcs (cheap : ∀ j, G.price j ≤ n X) :
    (graph G).arcs.card ≤ sizeBound (n X)^2 :=
  (card_le_univ _).trans (by rw [Fintype.card_prod,← sq]; exact Nat.pow_le_pow_left (vertices G cheap) _)

end DirectedSteiner.Ports
