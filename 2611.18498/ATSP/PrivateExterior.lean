import ATSP.SplitRestoration

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A J P : Type} (G : Network V A)
variable (entry exit : J → V)

/-- The same paired boundary labels give both exterior networks. Taking
the marker to be constant gives the ordinary single-exterior network;
the identity marker gives the private one. -/
def pairedExterior (mark : J → P) : Network (V ⊕ P) (A ⊕ (J × Bool)) where
  tail
    | .inl a => .inl (G.tail a)
    | .inr (j, false) => .inl (exit j)
    | .inr (j, true) => .inr (mark j)
  head
    | .inl a => .inl (G.head a)
    | .inr (j, false) => .inr (mark j)
    | .inr (j, true) => .inl (entry j)

def pairedExteriorFlow {R : Type} (x : A → R) (mass : J → R) : A ⊕ (J × Bool) → R
  | .inl a => x a
  | .inr (j, _) => mass j

def pairedExteriorRank (rank : V → ℕ) : V ⊕ P → ℕ
  | .inl v => rank v + 1
  | .inr _ => 0

section Finite

variable [Fintype A] [Fintype J]

/-- Splitting the exterior changes no real port marginals, and every
private vertex is balanced separately. -/
theorem paired_exterior_balanced {R : Type} [AddCommMonoid R]
    (x : A → R) (mass : J → R) (mark : J → P)
    (hb : (G.pairedExterior entry exit (fun _ : J => ())).Balanced (pairedExteriorFlow x mass)) :
    (G.pairedExterior entry exit mark).Balanced (pairedExteriorFlow x mass) := by
  intro v
  rcases v with v | p
  · have h := hb (.inl v)
    unfold indegree outdegree at h ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h ⊢
    simpa only [pairedExterior, Fintype.sum_prod_type, Fintype.sum_bool, pairedExteriorFlow,
      Sum.inl.injEq, reduceCtorEq, if_false, zero_add, add_zero] using h
  · unfold indegree outdegree
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [pairedExterior, Fintype.sum_prod_type, pairedExteriorFlow]

/-- Real cuts are preserved exactly when a common exterior is split into
private vertices. In particular the cover uses the original real cuts. -/
theorem paired_exterior_incoming {R : Type} [AddCommMonoid R]
    (flow : A ⊕ (J × Bool) → R) (mark : J → P) (S : Set V) :
    (G.pairedExterior entry exit mark).incoming flow (Sum.inl '' S) =
      (G.pairedExterior entry exit (fun _ : J => ())).incoming flow (Sum.inl '' S) := by
  unfold incoming
  apply Finset.sum_congr rfl
  intro e _
  rcases e with a | ⟨j, b⟩
  · simp [enters, pairedExterior]
  · cases b <;> simp [enters, pairedExterior]

/-- Use the witness on the ordinary quotient on the same labelled
boundary arcs after giving each pair its own exterior vertex.
Witness divergence is unchanged at all real vertices. -/
theorem paired_exterior_witness (x f : A ⊕ (J × Bool) → ℝ)
    (rank : V → ℕ) (B : Set V)
    (hw : (G.pairedExterior entry exit (fun _ : J => ())).Witness (pairedExteriorRank rank)
      ((Sum.inl '' B) ∪ Set.range Sum.inr) x f) :
    (G.pairedExterior entry exit (id : J → J)).Witness (pairedExteriorRank rank)
      ((Sum.inl '' B) ∪ Set.range Sum.inr) x f := by
  refine ⟨hw.nonneg, hw.le_flow, ?_, ?_, ?_⟩
  · intro a ha
    apply hw.forward
    rcases a with a | ⟨j, b⟩
    · exact ha
    · cases b <;> exact ha
  · intro a ha
    apply hw.backward
    rcases a with a | ⟨j, b⟩
    · exact ha
    · cases b <;> exact ha
  · intro v hv
    rcases v with v | p
    · have h : Sum.inl v ∉ ((Sum.inl '' B) ∪ Set.range Sum.inr : Set (V ⊕ Unit)) := by
        intro hm
        rcases hm with ⟨w, hw, he⟩ | ⟨q, hq⟩
        · exact hv (Or.inl ⟨w, hw, by cases he; rfl⟩)
        · cases hq
      have hf := hw.divergence_nonneg (.inl v) h
      unfold divergence indegree outdegree at hf ⊢
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hf ⊢
      simpa only [pairedExterior, Fintype.sum_prod_type, Fintype.sum_bool,
        Sum.inl.injEq, reduceCtorEq, if_false, zero_add, add_zero] using hf
    · exact (hv (Or.inr ⟨p, rfl⟩)).elim

/-- The two arcs of a private pair have equal multiplicity in every
circulation, so one complete return can replace each private visit. -/
theorem paired_exterior_integral_pair (F : A ⊕ (J × Bool) → ℕ)
    (hF : (G.pairedExterior entry exit (id : J → J)).Balanced F) (j : J) :
    F (.inr (j, false)) = F (.inr (j, true)) := by
  have h := hF (.inr j)
  unfold indegree outdegree at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simpa [pairedExterior, Fintype.sum_prod_type, Fintype.sum_bool] using h

end Finite

end ATSP.Network
