import DirectedSteiner.Models.Circuit
import DirectedSteiner.Orienteering

/-! Section 21. Use one fixed family of spanning trees for the common
simplex and the monotone discount formula. Pruning connects arbitrary
feasible subgraphs to this family without increasing cost. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Simplex

variable {X T : Type} [Fintype X] (G : Layered X T) {m d : ℕ} {Γ : ℝ}

def trees := G.arcs.powerset.filter fun A => G.Tree A ∧ G.Spans A

theorem two_costs (hmin : (∃ A, G.Tree A ∧ G.Spans A ∧ A.card = m) ∧
    ∀ A, G.Tree A → G.Spans A → m ≤ A.card)
    (hd : 1 ≤ d) (hm : d ≤ m) (hΓ : 1 ≤ Γ) :
    let n := Fintype.card X
    let F := trees G
    (pairs F d).card ≤ n^(2*d+1) ∧
    (∀ A, G.Tree A → G.Spans A → feasible F d (represent d A) ∧
      ∀ w, objective F d w (represent d A) = value w A) ∧
    (∀ w, Bounded w Γ → ∀ L, (∀ A, G.Valid A → G.Spans A → L ≤ value w A) →
      ∀ x, feasible F d x → L ≤ ratio Γ m d * objective F d w x) ∧
    ratio Γ m d ≤ Γ - (Γ-1)*d/(m+(d:ℝ)) ∧
    ∀ K, Formula (X × X) (1+n^(2*d+1)*(1+d*2+1+1)+1) (accept F d Γ K) ∧
      ∀ x, ((∃ A, G.Valid A ∧ G.Spans A ∧ value (discount Γ x) A ≤ K) →
        accept F d Γ K x = 1) ∧
      ((∀ A, G.Valid A → G.Spans A → ratio Γ m d * K < value (discount Γ x) A) →
        accept F d Γ K x = 0) := by
  have mem {A : Finset (X × X)} : A ∈ trees G ↔ G.Tree A ∧ G.Spans A :=
    ⟨fun h => (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨mem_powerset.mpr (G.valid_iff.mp h.1.1),h⟩⟩
  have hF : Minimum (trees G) m := by
    obtain ⟨A,ht,hs,he⟩ := hmin.1
    exact ⟨⟨A,mem.mpr ⟨ht,hs⟩,he⟩,fun B hb => hmin.2 B (mem.mp hb).1 (mem.mp hb).2⟩
  have hn : ∀ A ∈ trees G, A.card < Fintype.card X := by
    intro A ha
    have hp : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨G.root⟩
    exact (Layered.tree_size (mem.mp ha).1).trans_lt (Nat.sub_lt hp Nat.one_pos)
  have he : Fintype.card (X × X) ≤ (Fintype.card X)^2 := by rw [Fintype.card_prod,sq]
  obtain ⟨hsize,hrep,hsound,hr⟩ := vanishing hF hn he hΓ hd hm
  refine ⟨hsize,fun A ht hs => hrep A (mem.mpr ⟨ht,hs⟩),?_,hr,?_⟩
  · intro w hw L hl
    exact hsound w hw L (fun A ha => hl A (mem.mp ha).1.1 (mem.mp ha).2)
  · intro K
    obtain ⟨hf,hgap⟩ := vanishing_circuit hF hn he hΓ hd hm K
    refine ⟨hf,fun x => ⟨?_,?_⟩⟩
    · rintro ⟨A,ha,hs,hk⟩
      obtain ⟨B,hsub,ht,hreach⟩ := G.prune ha
      have hB : G.Spans B := fun t => (hreach _).mpr (hs t)
      apply (hgap x).1
      refine ⟨B,mem.mpr ⟨ht,hB⟩,le_trans ?_ hk⟩
      exact sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ => zero_le_one.trans (discount_bounded hΓ x e).1)
    · intro h
      exact (hgap x).2 (fun A ha => h A (mem.mp ha).1.1 (mem.mp ha).2)

end DirectedSteiner.Models.Simplex
