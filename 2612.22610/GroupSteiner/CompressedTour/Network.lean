import GroupSteiner.CompressedTour.Layout

/-! An explicitly listed undirected multigraph. The outer theorem clears
the common denominator of its nonnegative rational edge costs. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

structure Network (V E G : Type) where
  root : V
  left : E → V
  right : E → V
  price : E → ℕ
  groups : V → Finset G

namespace Network
variable {V E G : Type} (N : Network V E G)

def Joins (e : E) (u v : V) :=
  (N.left e = u ∧ N.right e = v) ∨ (N.right e = u ∧ N.left e = v)

def bill (S : Finset E) := ∑ e ∈ S, N.price e

inductive Hike (S : Finset E) : V → V → ℕ → Prop
  | idle (v : V) : Hike S v v 0
  | edge {u v : V} {e : E} (he : e ∈ S) (h : N.Joins e u v) : Hike S u v (N.price e)
  | join {u v w : V} {a b : ℕ} (p : Hike S u v a) (q : Hike S v w b) :
      Hike S u w (a+b)

def Reach (S : Finset E) (u v : V) := ∃ c, N.Hike S u v c

/-- The construction order of a tree rooted at N.root. An edge must add
exactly one new vertex. Parallel edges and isolated roots are allowed. -/
inductive Tree : Finset E → Finset V → Prop
  | root : Tree ∅ {N.root}
  | grow {S U} {e : E} {u v : V} (t : Tree S U) (hu : u ∈ U)
      (hv : v ∉ U) (hj : N.Joins e u v) (he : e ∉ S) : Tree (insert e S) (insert v U)

def Covers (S : Finset E) (a : Finset G) :=
  ∀ i ∈ a, ∃ v, N.Reach S N.root v ∧ i ∈ N.groups v

def Feasible [Fintype G] (S : Finset E) :=
  (∃ U, N.Tree S U) ∧ N.Covers S univ

variable {N} {S T : Finset E} {U : Finset V} {a b : Finset G} {u v w : V} {e : E} {c : ℕ}

theorem Joins.symm (h : N.Joins e u v) : N.Joins e v u := by
  rcases h with ⟨hl,hr⟩|⟨hr,hl⟩
  · exact Or.inr ⟨hr,hl⟩
  · exact Or.inl ⟨hl,hr⟩

theorem bill_mono (N : Network V E G) (h : S ⊆ T) : N.bill S ≤ N.bill T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem bill_union (N : Network V E G) (S T : Finset E) :
    N.bill (S ∪ T) ≤ N.bill S + N.bill T := by
  have he : N.bill (S ∪ T) + N.bill (S ∩ T) = N.bill S + N.bill T := sum_union_inter
  omega

theorem Hike.symm (h : N.Hike S u v c) : N.Hike S v u c := by
  induction h with
  | idle => exact .idle _
  | edge he hj => exact .edge he hj.symm
  | join _ _ p q => rw [add_comm]; exact q.join p

theorem Hike.mono (h : N.Hike S u v c) (hs : S ⊆ T) : N.Hike T u v c := by
  induction h with
  | idle => exact .idle _
  | edge he hj => exact .edge (hs he) hj
  | join _ _ p q => exact p.join q

theorem Reach.refl (N : Network V E G) (S : Finset E) (u : V) : N.Reach S u u :=
  ⟨0,.idle u⟩

theorem Reach.symm (h : N.Reach S u v) : N.Reach S v u := h.elim fun _ p => ⟨_,p.symm⟩

theorem Reach.trans (h : N.Reach S u v) (k : N.Reach S v w) : N.Reach S u w :=
  h.elim fun _ p => k.elim fun _ q => ⟨_,p.join q⟩

theorem Reach.mono (h : N.Reach S u v) (hs : S ⊆ T) : N.Reach T u v :=
  h.elim fun _ p => ⟨_,p.mono hs⟩

theorem Covers.mono (h : N.Covers S a) (hs : S ⊆ T) (hb : b ⊆ a) : N.Covers T b := by
  intro i hi
  obtain ⟨v,hv,hg⟩ := h i (hb hi)
  exact ⟨v,hv.mono hs,hg⟩

theorem Covers.union [DecidableEq G] (h : N.Covers S a) (k : N.Covers T b) :
    N.Covers (S ∪ T) (a ∪ b) := by
  intro i hi
  rcases mem_union.mp hi with h₁|h₂
  · exact h.mono subset_union_left Subset.rfl i h₁
  · exact k.mono subset_union_right Subset.rfl i h₂

theorem Tree.size (h : N.Tree S U) : U.card = S.card+1 := by
  induction h with
  | root => simp
  | grow _ _ hv _ he ih => rw [card_insert_of_notMem hv,card_insert_of_notMem he,ih]

theorem Tree.contains (h : N.Tree S U) : N.root ∈ U := by
  induction h with
  | root => exact mem_singleton_self _
  | grow _ _ _ _ _ ih => exact mem_insert_of_mem ih

theorem Tree.ends (h : N.Tree S U) (he : e ∈ S) : N.left e ∈ U ∧ N.right e ∈ U := by
  induction h with
  | root => simp at he
  | grow _ hu _ hj _ ih =>
    rcases mem_insert.mp he with rfl|he
    · rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hu]
    · exact ⟨mem_insert_of_mem (ih he).1,mem_insert_of_mem (ih he).2⟩

theorem Tree.visits (h : N.Tree S U) (hu : u ∈ U) : N.Reach S N.root u := by
  induction h generalizing u with
  | root => rw [mem_singleton.mp hu]; exact Reach.refl ..
  | @grow S U e v w _ hv _ hj _ ih =>
    rcases mem_insert.mp hu with rfl | hu
    · exact ((ih hv).mono (subset_insert _ _)).trans ⟨_,.edge (mem_insert_self ..) hj⟩
    · exact (ih hu).mono (subset_insert ..)

theorem Hike.closed (h : N.Hike S u v c) (hu : u ∈ U)
    (hc : ∀ e ∈ S, ∀ a ∈ U, ∀ b, N.Joins e a b → b ∈ U) : v ∈ U := by
  induction h with
  | idle => exact hu
  | edge he hj => exact hc _ he _ hu _ hj
  | join _ _ p q => exact q (p hu)

theorem Tree.only (h : N.Tree S U) (hv : N.Reach S N.root v) : v ∈ U := by
  obtain ⟨_,p⟩ := hv
  apply p.closed h.contains
  intro e he a _ b hj
  rcases hj with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact (h.ends he).2
  · exact (h.ends he).1

end Network
end GroupSteiner
