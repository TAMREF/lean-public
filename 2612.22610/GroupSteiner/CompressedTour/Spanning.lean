import GroupSteiner.CompressedTour.Network

/-! A greedy spanning tree of the root component. This discards every
edge in an unrelated component, including unused zero-cost edges. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network

variable {V E G : Type} [Fintype V] (N : Network V E G) (S : Finset E)

def frontier (U : Finset V) :=
  (S ×ˢ (U ×ˢ (univ : Finset V))).filter
    fun p => p.2.2 ∉ U ∧ N.Joins p.1 p.2.1 p.2.2

theorem frontier_size (U : Finset V) :
    (N.frontier S U).card ≤ S.card * (Fintype.card V)^2 := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_product,card_univ,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_univ U))

def extend : ℕ → Finset E → Finset V → Finset E
  | 0, T, _ => T
  | n+1, T, U =>
    if h : (N.frontier S U).Nonempty then
      let p := h.choose
      extend n (insert p.1 T) (insert p.2.2 U)
    else T

theorem extend_spec {T : Finset E} {U : Finset V} {n : ℕ}
    (ht : N.Tree T U) (hsub : T ⊆ S) (hn : Fintype.card V ≤ n+U.card) :
    ∃ W, N.Tree (N.extend S n T U) W ∧ N.extend S n T U ⊆ S ∧
      ∀ v, N.Reach S N.root v → v ∈ W := by
  induction n generalizing T U with
  | zero =>
    have he := eq_univ_of_card U (by have := card_le_univ U; omega)
    exact ⟨U,ht,hsub,fun v _ => he ▸ mem_univ v⟩
  | succ n ih =>
    rw [extend]
    split
    · rename_i h
      let p := h.choose
      obtain ⟨hp,hv,hj⟩ := mem_filter.mp h.choose_spec
      have hs := (mem_product.mp hp).1
      have hu := (mem_product.mp (mem_product.mp hp).2).1
      have he : p.1 ∉ T := by
        intro he
        have hh := ht.ends he
        apply hv
        rcases hj with ⟨_,h₂⟩|⟨_,h₂⟩
        · exact h₂ ▸ hh.2
        · exact h₂ ▸ hh.1
      apply ih (ht.grow hu hv hj he) (insert_subset hs hsub)
      rw [card_insert_of_notMem hv]
      omega
    · rename_i h
      refine ⟨U,ht,hsub,?_⟩
      rintro v ⟨_,p⟩
      apply p.closed ht.contains
      intro e he a ha b hj
      by_contra hb
      exact h ⟨(e,a,b),mem_filter.mpr ⟨mem_product.mpr
        ⟨he,mem_product.mpr ⟨ha,mem_univ _⟩⟩,hb,hj⟩⟩

def span := N.extend S (Fintype.card V) ∅ {N.root}

theorem span_spec :
    (∃ W, N.Tree (N.span S) W) ∧ N.span S ⊆ S ∧ N.bill (N.span S) ≤ N.bill S ∧
    ∀ v, N.Reach S N.root v → N.Reach (N.span S) N.root v := by
  obtain ⟨W,hw,hs,hc⟩ := N.extend_spec S .root (empty_subset S)
    (Nat.le_add_right (Fintype.card V) _)
  exact ⟨⟨W,hw⟩,hs,N.bill_mono hs,fun v hv => hw.visits (hc v hv)⟩

theorem span_covers {a : Finset G} (h : N.Covers S a) : N.Covers (N.span S) a := by
  intro i hi
  obtain ⟨v,hv,hg⟩ := h i hi
  exact ⟨v,(N.span_spec S).2.2.2 v hv,hg⟩

end GroupSteiner.Network
