import DirectedSteiner.Rounding.Network

/-! Add a single entering arc per new vertex. Pruning preserves the
entire root component and never increases any nonnegative cost. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Net

variable {V : Type} (G : Net V) (S : Arcs V)

def frontier (U : Finset V) := S.filter fun e => e.1 ∈ U ∧ e.2 ∉ U

def extend : ℕ → Finset V → Arcs V → Arcs V
  | 0, _, A => A
  | d+1, U, A =>
    if h : (frontier S U).Nonempty then
      extend d (insert h.choose.2 U) (insert h.choose A)
    else A

variable [Fintype V]

theorem extended {A : Arcs V} {U : Finset V} {d : ℕ} (hg : Grow G.root U A)
    (ha : A ⊆ S) (hd : Fintype.card V ≤ d+U.card) :
    ∃ W, Grow G.root W (extend S d U A) ∧ extend S d U A ⊆ S ∧
      ∀ v, Reach G.root S v → v ∈ W := by
  induction d generalizing U A with
  | zero =>
    have he := eq_univ_of_card U (by have := card_le_univ U; omega)
    exact ⟨U,hg,ha,fun v _ => he ▸ mem_univ v⟩
  | succ d ih =>
    rw [extend]
    split
    · rename_i h
      obtain ⟨he,hu,hv⟩ := mem_filter.mp h.choose_spec
      apply ih (hg.add hu hv) (insert_subset he ha)
      rw [card_insert_of_notMem hv]
      omega
    · rename_i h
      refine ⟨U,hg,ha,?_⟩
      intro v hv
      induction hv with
      | root => exact hg.contains
      | @step u v _ he ih =>
          by_contra hn
          exact h ⟨(u,v),mem_filter.mpr ⟨he,ih,hn⟩⟩

def prune := extend S (Fintype.card V) {G.root} ∅

theorem prune_spec : G.prune S ⊆ S ∧ ∃ W, Grow G.root W (G.prune S) ∧
    ∀ v, Reach G.root S v → v ∈ W := by
  obtain ⟨W,hw,hs,hc⟩ := G.extended S Grow.root (empty_subset _)
    (Nat.le_add_right (Fintype.card V) _)
  exact ⟨hs,W,hw,hc⟩

theorem pruned (hs : G.Feasible S) : G.Tree (G.prune S) := by
  obtain ⟨ha,W,hw,hc⟩ := G.prune_spec S
  exact ⟨⟨ha.trans hs.1,fun v hv => hw.reached _ (hc v (hs.2 v hv))⟩,W,hw⟩

theorem prune_cost (c : Cost V) : c.bill (G.prune S) ≤ c.bill S :=
  c.mono (G.prune_spec S).1

theorem minimal_tree (hm : G.Minimal S) : G.Tree S :=
  (hm.2 _ (G.prune_spec S).1 (G.pruned S hm.1).1) ▸ G.pruned S hm.1

end Net
end DirectedSteiner.Rounding
