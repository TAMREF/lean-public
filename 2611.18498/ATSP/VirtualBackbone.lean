import ATSP.MergeBound

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype A] (G : Network V A)

noncomputable section

/-- The auxiliary star provides only the connectivity of the virtual
backbone. The new arcs have fractional value zero and are absent from
the circuits returned by the cover. -/
def withVirtualBackbone (vertices : Set V) (root : V) : Network V (A ⊕ (↥vertices × Bool)) where
  tail
    | .inl a => G.tail a
    | .inr (_, false) => root
    | .inr (v, true) => v.1
  head
    | .inl a => G.head a
    | .inr (v, false) => v.1
    | .inr (_, true) => root

variable [Fintype V]

local instance (vertices : Set V) : Fintype ↥vertices := Fintype.ofFinite _

def virtualBackbone (vertices : Set V) (root : V) (hroot : root ∈ vertices) :
    (G.withVirtualBackbone vertices root).Backbone where
  arcs := Sum.elim (fun _ => 0) (fun _ => 1)
  root := root
  balanced := by
    intro v
    unfold indegree outdegree
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [withVirtualBackbone, Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro u _
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp [add_comm]
  connected := by
    intro v hv
    obtain ⟨e, he, hv⟩ := hv
    rcases e with a | ⟨u, b⟩
    · cases he
    · have h : v ∈ vertices := by
        cases b
        · exact hv.elim (fun e => e ▸ hroot) (fun e => e ▸ u.2)
        · exact hv.elim (fun e => e ▸ u.2) (fun e => e ▸ hroot)
      exact .single ⟨.inr (⟨v, h⟩, false), Nat.zero_lt_one, Or.inl ⟨rfl, rfl⟩⟩

theorem virtualBackbone_vertices (vertices : Set V) (root : V) (hroot : root ∈ vertices) :
    (G.virtualBackbone vertices root hroot).vertices = vertices := by
  ext v
  constructor
  · rintro (rfl | ⟨a, h, he⟩)
    · exact hroot
    · rcases a with a | ⟨w, b⟩
      · cases h
      · cases b
        · exact he.elim (fun e => e ▸ hroot) (fun e => e ▸ w.2)
        · exact he.elim (fun e => e ▸ w.2) (fun e => e ▸ hroot)
  · intro hv
    exact Or.inr ⟨.inr (⟨v, hv⟩, false), Nat.zero_lt_one, Or.inr rfl⟩

/-- Extend the actual quotient data by the zero-flow auxiliary arcs.
The cuts and prescribed degrees are those of the original labelled graph. -/
def virtual_merge_input (vertices : Set V) (root : V) (hroot : root ∈ vertices)
    (x f : A → ℚ) (objective : A → ℝ) (rank : V → ℕ) (designated : Set V)
    (hb : G.Balanced x)
    (hw : G.Witness rank vertices (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (hcut : ∀ S : Set V, S.Nonempty → S ⊆ verticesᶜ → 1 ≤ G.incoming (fun a => (x a : ℝ)) S)
    (hdesignated : designated ⊆ verticesᶜ)
    (hunit : ∀ v ∈ designated, G.indegree x v = 1 ∧ G.outdegree x v = 1)
    (hobj : ∀ a, G.tail a ∉ vertices → G.head a ∉ vertices → 0 ≤ objective a) :
    (G.withVirtualBackbone vertices root).MergeCoverInput (G.virtualBackbone vertices root hroot) := by
  let N := G.withVirtualBackbone vertices root
  let B := G.virtualBackbone vertices root hroot
  let x' : A ⊕ (↥vertices × Bool) → ℚ := Sum.elim x (fun _ => 0)
  let f' : A ⊕ (↥vertices × Bool) → ℚ := Sum.elim f (fun _ => 0)
  have hB : B.vertices = vertices := G.virtualBackbone_vertices vertices root hroot
  have hin {R : Type} [AddCommMonoid R] (g : A → R) (v : V) :
      N.indegree (Sum.elim g (fun _ => 0)) v = G.indegree g v := by
    unfold indegree
    rw [Fintype.sum_sum_type]
    simp [N, withVirtualBackbone]
  have hout {R : Type} [AddCommMonoid R] (g : A → R) (v : V) :
      N.outdegree (Sum.elim g (fun _ => 0)) v = G.outdegree g v := by
    unfold outdegree
    rw [Fintype.sum_sum_type]
    simp [N, withVirtualBackbone]
  have hcut' {R : Type} [AddCommMonoid R] (g : A → R) (S : Set V) :
      N.incoming (Sum.elim g (fun _ => 0)) S = G.incoming g S := by
    unfold incoming
    rw [Fintype.sum_sum_type]
    simp [enters, N, withVirtualBackbone]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  have hc {g : A → ℚ} : (fun e => ((Sum.elim g (fun _ => 0) e : ℚ) : ℝ)) =
      Sum.elim (fun a => (g a : ℝ)) (fun _ : ↥vertices × Bool => 0) := by
    funext e
    cases e <;> simp
  refine {
    x := x'
    witness := f'
    objective := Sum.elim objective (fun _ => 0)
    rank := rank
    designated := designated
    balanced := fun v => (hin x v).trans ((hb v).trans (hout x v).symm)
    feasible := ?_
    cuts := ?_
    designatedOutside := hB.symm ▸ hdesignated
    unit := ?_
    nonnegative := ?_
  }
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (a | e)
      · exact hw.nonneg a
      · simp [f']
    · rintro (a | e)
      · exact hw.le_flow a
      · exact le_rfl
    · rintro (a | e) he
      · exact hw.forward a he
      · rfl
    · rintro (a | e) he
      · exact hw.backward a he
      · simp [f']
    · intro v hv
      change 0 ≤ N.divergence (fun e => ((Sum.elim f (fun _ => 0) e : ℚ) : ℝ)) v
      rw [hc, divergence, hout, hin]
      exact hw.divergence_nonneg v (hB ▸ hv)
  · intro S hS hsub
    change 1 ≤ N.incoming (fun e => ((Sum.elim x (fun _ => 0) e : ℚ) : ℝ)) S
    rw [hc, hcut']
    exact hcut S hS (hB ▸ hsub)
  · intro v hv
    change N.indegree (Sum.elim x (fun _ => 0)) v = 1 ∧ N.outdegree (Sum.elim x (fun _ => 0)) v = 1
    rw [hin, hout]
    exact hunit v hv
  · rintro (a | e) ht hh
    · exact hobj a (hB ▸ ht) (hB ▸ hh)
    · exact le_rfl

omit [Fintype V] [Fintype A] in
private theorem Walk.restore_labels {E : Type} (N : Network V E) (label : A → E)
    (ht : ∀ a, G.tail a = N.tail (label a)) (hh : ∀ a, G.head a = N.head (label a))
    {u v : V} (P : N.Walk u v) (hP : ∀ e ∈ P.arcs, ∃ a, label a = e) :
    ∃ R : G.Walk u v, R.arcs.map label = P.arcs ∧ R.vertices = P.vertices := by
  have consAt (a : A) {s t w : V} (hs : G.tail a = s) (ht : G.head a = t) (P : G.Walk t w) :
      ∃ R : G.Walk s w, R.arcs = a :: P.arcs ∧ R.vertices = insert s P.vertices := by
    subst s
    subst t
    exact ⟨.cons a P, rfl, rfl⟩
  induction P with
  | nil u => exact ⟨.nil u, rfl, rfl⟩
  | cons e P ih =>
    obtain ⟨a, rfl⟩ := hP e List.mem_cons_self
    obtain ⟨R, hR, hV⟩ := ih (fun b hb => hP b (List.mem_cons_of_mem _ hb))
    obtain ⟨S, hS, hsV⟩ := consAt a (ht a) (hh a) R
    exact ⟨S, by rw [hS, List.map_cons, hR]; rfl, by rw [hsV, hV]; rfl⟩

/-- A returned local circuit is an original quotient circuit. Its
vertices avoid the virtual backbone, so no auxiliary arc can occur. -/
theorem restore_virtual_local_circuit (vertices : Set V) (root : V) (hr : root ∈ vertices)
    (C : (G.withVirtualBackbone vertices root).Circuit)
    (hC : ∀ v ∈ C.2.vertices, v ∉ (G.virtualBackbone vertices root hr).vertices) :
    ∃ R : G.Circuit, R.2.arcs.map Sum.inl = C.2.arcs ∧ R.2.vertices = C.2.vertices := by
  obtain ⟨P, ha, hv⟩ := Walk.restore_labels G (G.withVirtualBackbone vertices root) Sum.inl
    (fun _ => rfl) (fun _ => rfl) C.2 (fun e he => by
      rcases e with a | ⟨v, b⟩
      · exact ⟨a, rfl⟩
      · have he' := (C.2.endpoints_mem he).1
        have hn := hC _ he'
        rw [G.virtualBackbone_vertices vertices root hr] at hn
        exact (hn (by cases b <;> first | exact hr | exact v.2)).elim)
  exact ⟨⟨C.1, P⟩, ha, hv⟩

/-- Drop the bookkeeping labels from a terminal split circuit.
The proved cover support property excludes all zero-flow backbone arcs
and excludes their use in the certificate for an upward switch. -/
theorem restore_virtual_split_circuit (vertices : Set V) (root : V) (hr : root ∈ vertices)
    (x : A → ℚ) (rank : V → ℕ)
    (C : (G.withVirtualBackbone vertices root).coverSplit.Circuit)
    (hC : ∀ e ∈ C.2.arcs, (G.withVirtualBackbone vertices root).CoverSplitAllowed
      (Sum.elim x (fun _ => 0)) rank (G.virtualBackbone vertices root hr).vertices e) :
    ∃ R : G.coverSplit.Circuit,
      R.2.arcs.map (fun e : (A × Bool) ⊕ (V × Bool) => e.elim
        (fun ab => .inl (.inl ab.1, ab.2)) Sum.inr) = C.2.arcs ∧
      R.2.vertices = C.2.vertices ∧
      ∀ e ∈ R.2.arcs, G.CoverSplitAllowed x rank vertices e := by
  let N := G.withVirtualBackbone vertices root
  let B := G.virtualBackbone vertices root hr
  let label (e : (A × Bool) ⊕ (V × Bool)) :
      ((A ⊕ (↥vertices × Bool)) × Bool) ⊕ (V × Bool) :=
    e.elim (fun ab => .inl (.inl ab.1, ab.2)) Sum.inr
  have ht (e : (A × Bool) ⊕ (V × Bool)) : G.coverSplit.tail e = N.coverSplit.tail (label e) := by
    rcases e with ⟨a, b⟩ | ⟨v, b⟩ <;> rfl
  have hh (e : (A × Bool) ⊕ (V × Bool)) : G.coverSplit.head e = N.coverSplit.head (label e) := by
    rcases e with ⟨a, b⟩ | ⟨v, b⟩ <;> rfl
  have he (e : ((A ⊕ (↥vertices × Bool)) × Bool) ⊕ (V × Bool)) (he : e ∈ C.2.arcs) :
      ∃ a, label a = e := by
    rcases e with ⟨a, b⟩ | s
    · rcases a with a | ⟨v, d⟩
      · exact ⟨.inl (a, b), rfl⟩
      · have ht : N.tail (.inr (v, d)) ∈ B.vertices := by
          rw [G.virtualBackbone_vertices vertices root hr]
          cases d <;> first | exact hr | exact v.2
        have hp : 0 < (0 : ℚ) := by
          cases b <;> exact (hC _ he).2 (Or.inl ht)
        exact ((lt_irrefl 0) hp).elim
    · exact ⟨.inr s, rfl⟩
  obtain ⟨P, hPa, hPv⟩ := Walk.restore_labels G.coverSplit N.coverSplit label ht hh C.2 he
  refine ⟨⟨C.1, P⟩, hPa, hPv, ?_⟩
  intro e he
  have hm := hC (label e) (hPa ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  rw [G.virtualBackbone_vertices vertices root hr] at hm
  rcases e with ⟨a, b⟩ | ⟨v, b⟩
  · cases b <;> exact hm
  · cases b
    · obtain ⟨hv, a, ha, hp, hs⟩ := hm
      rcases a with a | a
      · exact ⟨hv, a, ha, hp, hs⟩
      · exact ((lt_irrefl 0) hp).elim
    · trivial


end
end ATSP.Network
