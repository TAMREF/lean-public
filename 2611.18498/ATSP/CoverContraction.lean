import ATSP.CoverNormalize
import ATSP.CoverRoot
import ATSP.CoverRestore

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} (G : Network V A)

/-- A forward residual step decreases the witness. A reversed step
increases it on the same original arc. -/
def coverWitnessResidual : Network V (A × Bool) where
  tail e := if e.2 then G.tail e.1 else G.head e.1
  head e := if e.2 then G.head e.1 else G.tail e.1

section Primary

variable [Fintype A] {I : Type} [Fintype I]

/-- A residual circuit that adds flow only inside parts cannot reduce
any positive boundary amount of an optimal witness. -/
theorem cover_primary_no_exchange (x f : A → ℝ) (rank : V → ℕ) (B : Set V)
    (part : I → Set V) (hf : G.Witness rank B x f)
    (hmin : ∀ p, G.Witness rank B x p → G.witnessBoundary part f ≤ G.witnessBoundary part p)
    {v : V} (P : G.coverWitnessResidual.Walk v v)
    (hforward : ∀ a, (a, true) ∈ P.arcs → 0 < f a)
    (hreverse : ∀ a, (a, false) ∈ P.arcs → f a < x a)
    (hReverseBoundary : ∀ a, (a, false) ∈ P.arcs → ∀ i,
      ¬G.enters (part i) a ∧ ¬G.enters (part i)ᶜ a)
    (hRank : ∀ a b, (a, b) ∈ P.arcs → rank (G.tail a) = rank (G.head a)) :
    ∀ a, (a, true) ∈ P.arcs → ∀ i, ¬G.enters (part i) a ∧ ¬G.enters (part i)ᶜ a := by
  let plus (a : A) : ℝ := P.counts (a, false)
  let minus (a : A) : ℝ := P.counts (a, true)
  let direction (a : A) := plus a - minus a
  have hPlus (a : A) : 0 ≤ plus a := by dsimp [plus]; positivity
  have hMinus (a : A) : 0 ≤ minus a := by dsimp [minus]; positivity
  have hzPlus (a : A) (h : (a, false) ∉ P.arcs) : plus a = 0 := by
    have h₀ : P.counts (a, false) = 0 := Nat.eq_zero_of_not_pos fun hp => h ((P.counts_pos _).1 hp)
    simp [plus, h₀]
  have hzMinus (a : A) (h : (a, true) ∉ P.arcs) : minus a = 0 := by
    have h₀ : P.counts (a, true) = 0 := Nat.eq_zero_of_not_pos fun hp => h ((P.counts_pos _).1 hp)
    simp [minus, h₀]
  have hDiv (u : V) : G.divergence direction u = 0 := by
    have hd := G.coverWitnessResidual.walk_divergence P u
    simp only [sub_self] at hd
    have hin : G.coverWitnessResidual.indegree (fun e => (P.counts e : ℝ)) u =
        G.outdegree plus u + G.indegree minus u := by
      unfold indegree outdegree
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, coverWitnessResidual, Bool.false_eq_true, if_false, if_true,
        Finset.sum_add_distrib]
      exact add_comm ..
    have hout : G.coverWitnessResidual.outdegree (fun e => (P.counts e : ℝ)) u =
        G.indegree plus u + G.outdegree minus u := by
      unfold indegree outdegree
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, coverWitnessResidual, Bool.false_eq_true, if_false, if_true,
        Finset.sum_add_distrib]
      exact add_comm ..
    unfold divergence at hd
    rw [hin, hout] at hd
    change G.divergence (fun a => plus a - minus a) u = 0
    rw [G.divergence_sub]
    unfold divergence
    linarith
  let slack : A ⊕ A → ℝ := Sum.elim f (fun a => x a - f a)
  let slope : A ⊕ A → ℝ := Sum.elim direction (fun a => -direction a)
  have hSlack (e) : 0 ≤ slack e := by
    rcases e with a | a
    · exact hf.nonneg a
    · exact sub_nonneg.mpr (hf.le_flow a)
  have hSlope (e) (he : slack e = 0) : 0 ≤ slope e := by
    rcases e with a | a
    · change f a = 0 at he
      change 0 ≤ plus a - minus a
      rw [hzMinus a (fun ha => (hforward a ha).ne' he), sub_zero]
      exact hPlus a
    · change x a - f a = 0 at he
      change 0 ≤ -(plus a - minus a)
      have hz := hzPlus a (fun ha => (sub_pos.mpr (hreverse a ha)).ne' he)
      linarith [hMinus a]
  obtain ⟨t, ht, hBox⟩ := ATSP.finite_feasible_step hSlack hSlope
  let p (a : A) := f a + t * direction a
  have hUnchanged (a : A) (ha : rank (G.tail a) ≠ rank (G.head a)) : p a = f a := by
    have he₁ := hzPlus a (fun h => ha (hRank a false h))
    have he₂ := hzMinus a (fun h => ha (hRank a true h))
    simp [p, direction, he₁, he₂]
  have hp : G.Witness rank B x p := by
    refine ⟨fun a => hBox (.inl a), ?_, ?_, ?_, ?_⟩
    · intro a
      have h := hBox (.inr a)
      change 0 ≤ x a - f a + t * (-direction a) at h
      dsimp [p]
      linarith
    · intro a ha
      rw [hUnchanged a ha.ne]
      exact hf.forward a ha
    · intro a ha
      rw [hUnchanged a ha.ne']
      exact hf.backward a ha
    · intro u hu
      change 0 ≤ G.divergence (fun a => f a + t * direction a) u
      rw [G.divergence_affine, hDiv, mul_zero, add_zero]
      exact hf.divergence_nonneg u hu
  have hCut (S : Set V) (hS : ∀ a, (a, false) ∈ P.arcs → ¬G.enters S a) :
      G.incoming p S = G.incoming f S - t * G.incoming minus S := by
    have hzero : G.incoming plus S = 0 := by
      unfold incoming
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : G.enters S a
      · simp [ha, hzPlus a (fun h => hS a h ha)]
      · simp [ha]
    unfold p
    rw [G.incoming_affine, show direction = (fun a => plus a - minus a) from rfl,
      G.incoming_sub, hzero]
    ring
  have hNoInc (S : Set V) (hS : ∀ a, (a, false) ∈ P.arcs → ¬G.enters S a) :
      G.incoming p S ≤ G.incoming f S := by
    rw [hCut S hS]
    apply sub_le_self
    exact mul_nonneg ht.le (Finset.sum_nonneg fun a _ => by split <;> simp_all)
  have hStrict (S : Set V) (hS : ∀ a, (a, false) ∈ P.arcs → ¬G.enters S a)
      (a : A) (ha : (a, true) ∈ P.arcs) (h : G.enters S a) :
      G.incoming p S < G.incoming f S := by
    rw [hCut S hS]
    apply sub_lt_self
    apply mul_pos ht
    refine Finset.sum_pos' (fun b _ => by split <;> simp_all) ⟨a, Finset.mem_univ _, ?_⟩
    rw [if_pos h]
    change 0 < (P.counts (a, true) : ℝ)
    exact_mod_cast (P.counts_pos _).2 ha
  have h₁ (i : I) := hNoInc (part i) (fun a ha => (hReverseBoundary a ha i).1)
  have h₂ (i : I) := hNoInc (part i)ᶜ (fun a ha => (hReverseBoundary a ha i).2)
  intro a ha i
  constructor
  · intro h
    have hs := hStrict (part i) (fun a ha => (hReverseBoundary a ha i).1) a ha h
    have hc : G.witnessBoundary part p < G.witnessBoundary part f :=
      Finset.sum_lt_sum (fun j _ => add_le_add (h₁ j) (h₂ j))
        ⟨i, Finset.mem_univ _, add_lt_add_of_lt_of_le hs (h₂ i)⟩
    exact (not_lt_of_ge (hmin p hp)) hc
  · intro h
    have hs := hStrict (part i)ᶜ (fun a ha => (hReverseBoundary a ha i).2) a ha h
    have hc : G.witnessBoundary part p < G.witnessBoundary part f :=
      Finset.sum_lt_sum (fun j _ => add_le_add (h₁ j) (h₂ j))
        ⟨i, Finset.mem_univ _, add_lt_add_of_le_of_lt (h₁ i) hs⟩
    exact (not_lt_of_ge (hmin p hp)) hc

end Primary
end ATSP.Network

namespace ATSP.Network

variable {V A I U : Type} [Fintype A] [Fintype I] (G : Network V A)

omit [Fintype A] [Fintype I] in
private theorem reverse_witness_walk {u v : V} (P : G.Walk u v) :
    ∃ Q : G.coverWitnessResidual.Walk v u,
      (∀ a, (a, true) ∉ Q.arcs) ∧ (∀ a, (a, false) ∈ Q.arcs ↔ a ∈ P.arcs) := by
  induction P with
  | nil u =>
    exact ⟨.nil u, by simp [Walk.arcs], by simp [Walk.arcs]⟩
  | cons a P ih =>
    obtain ⟨Q, hQ, hUse⟩ := ih
    let e : A × Bool := (a, false)
    let S : G.coverWitnessResidual.Walk (G.head a) (G.tail a) := .cons e (.nil _)
    refine ⟨Q.append S, ?_, ?_⟩
    · intro b
      rw [Walk.arcs_append]
      simp [Walk.arcs, S, e, hQ b]
    · intro b
      rw [Walk.arcs_append]
      simp [Walk.arcs, S, e, hUse b, or_comm]

omit [Fintype A] [Fintype I] in
theorem Walk.order_on_arc_of_closed {X E T : Type} [PartialOrder T] {K : Network X E}
    (rank : X → T) {v : X} (P : K.Walk v v)
    (h : ∀ e ∈ P.arcs, rank (K.tail e) ≤ rank (K.head e))
    (e : E) (he : e ∈ P.arcs) : rank (K.tail e) = rank (K.head e) := by
  obtain ⟨pre, post, hP, -⟩ := P.cut_at_arc he
  have monotone {s t : X} (Q : K.Walk s t)
      (hQ : ∀ a ∈ Q.arcs, rank (K.tail a) ≤ rank (K.head a)) : rank s ≤ rank t := by
    induction Q with
    | nil => exact le_rfl
    | cons a Q ih =>
      exact (hQ a List.mem_cons_self).trans (ih fun b hb => hQ b (List.mem_cons_of_mem _ hb))
  have h₁ := monotone pre fun a ha => h a (by rw [hP]; exact List.mem_append_left _ ha)
  have h₂ := monotone post fun a ha => h a (by rw [hP]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  exact le_antisymm (h e he) (h₂.trans h₁)

/-- Expand a contracted lower circuit into a feasible witness
exchange. Each connector inserted at an atom reverses a positive
upper path. A contracted circuit therefore cannot use a boundary of
any part, by the primary optimum. -/
theorem contracted_lower_circuit_no_boundary
    (x f : A → ℝ) (rank : V → ℕ) (B : Set V) (part atom : I → Set V)
    (hf : G.Witness rank B x f)
    (hmin : ∀ p, G.Witness rank B x p → G.witnessBoundary part f ≤ G.witnessBoundary part p)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hsub : ∀ i, atom i ⊆ part i)
    (hrank : ∀ i u v, u ∈ part i → v ∈ part i → rank u = rank v)
    (hstrong : ∀ i u, u ∈ atom i → ∀ v, v ∈ atom i →
      G.directedReach (G.internalSupport (fun a => x a - f a) (atom i)) u v)
    (collapse : V → U) (rep : U → V)
    (hRep : ∀ v, rep (collapse v) = v ∨ ∃ i, rep (collapse v) ∈ atom i ∧ v ∈ atom i)
    {u : U} (P : (G.mapCoverVertices collapse).Walk u u)
    (hP : ∀ a ∈ P.arcs, 0 < f a) :
    ∀ a ∈ P.arcs, ∀ i, ¬G.enters (part i) a ∧ ¬G.enters (part i)ᶜ a := by
  let D := G.coverWitnessResidual
  let allowed (a : A) := ∃ i, G.tail a ∈ atom i ∧ G.head a ∈ atom i ∧ f a < x a
  have reverseLink (v w : V) (h : v = w ∨ ∃ i, v ∈ atom i ∧ w ∈ atom i) :
      ∃ R : D.Walk v w, (∀ a, (a, true) ∉ R.arcs) ∧ (∀ a, (a, false) ∈ R.arcs → allowed a) := by
    rcases h with rfl | ⟨i, hv, hw⟩
    · exact ⟨.nil _, by simp [Walk.arcs], by simp [Walk.arcs]⟩
    · obtain ⟨Q, hQ⟩ := Walk.exists_of_directedReach (hstrong i w hw v hv)
      obtain ⟨R, hR, hr⟩ := G.reverse_witness_walk Q
      refine ⟨R, hR, fun a ha => ?_⟩
      have h := G.internalSupport_pos.1 (hQ a ((hr a).1 ha))
      exact ⟨i, h.2.1, h.2.2, sub_pos.mp h.1⟩
  have expand {u v : U} (Q : (G.mapCoverVertices collapse).Walk u v) :
      ∃ R : D.Walk (rep u) (rep v),
        (∀ a, (a, true) ∈ R.arcs ↔ a ∈ Q.arcs) ∧ (∀ a, (a, false) ∈ R.arcs → allowed a) := by
    induction Q with
    | nil => exact ⟨.nil _, by simp [Walk.arcs], by simp [Walk.arcs]⟩
    | cons a Q ih =>
      obtain ⟨before, hBefore, hB⟩ := reverseLink (rep (collapse (G.tail a))) (G.tail a) (hRep _)
      have he := hRep (G.head a)
      have he' : G.head a = rep (collapse (G.head a)) ∨
          ∃ i, G.head a ∈ atom i ∧ rep (collapse (G.head a)) ∈ atom i := by
        rcases he with he | ⟨i, h₁, h₂⟩
        · exact Or.inl he.symm
        · exact Or.inr ⟨i, h₂, h₁⟩
      obtain ⟨after, hAfter, hA⟩ := reverseLink _ _ he'
      obtain ⟨R, hR, hRest⟩ := ih
      let middle : D.Walk (G.tail a) (rep (collapse (G.head a))) :=
        Walk.cons (G := D) (a, true) after
      have harcs : (before.append (middle.append R)).arcs =
          before.arcs ++ (((a, true) :: after.arcs) ++ R.arcs) := by
        rw [Walk.arcs_append (G := D) before (middle.append R), Walk.arcs_append (G := D) middle R]
        rfl
      refine ⟨before.append (middle.append R), ?_, ?_⟩
      · intro b
        have h := congrArg (fun L : List (A × Bool) => (b, true) ∈ L) harcs
        refine h.to_iff.trans ?_
        simp [Walk.arcs, hBefore b, hAfter b, hR b]
      · intro b hb
        have hm : (b, false) ∈ before.arcs ++ (((a, true) :: after.arcs) ++ R.arcs) :=
          harcs ▸ hb
        simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, Bool.false_eq_true,
          and_false, false_or] at hm
        exact hm.elim (hB b) (fun h => h.elim (hA b) (hRest b))
  obtain ⟨R, hr, hAllowed⟩ := expand P
  have hMono (e : A × Bool) (he : e ∈ R.arcs) : rank (D.tail e) ≤ rank (D.head e) := by
    obtain ⟨a, b⟩ := e
    cases b
    · obtain ⟨i, ht, hh, -⟩ := hAllowed a he
      change rank (G.head a) ≤ rank (G.tail a)
      exact (hrank i _ _ (hsub i hh) (hsub i ht)).le
    · change rank (G.tail a) ≤ rank (G.head a)
      by_contra! hn
      have hpos := hP a ((hr a).1 he)
      rw [hf.backward a hn] at hpos
      exact (lt_irrefl 0 hpos)
  have hReverse (a : A) (ha : (a, false) ∈ R.arcs) (i : I) :
      ¬G.enters (part i) a ∧ ¬G.enters (part i)ᶜ a := by
    obtain ⟨j, ht, hh, -⟩ := hAllowed a ha
    by_cases he : j = i
    · subst j
      exact ⟨fun h => h.1 (hsub i ht), fun h => h.2 (hsub i hh)⟩
    · have ht' : G.tail a ∉ part i :=
        fun h => Set.disjoint_left.mp (hdisj j i he) (hsub j ht) h
      have hh' : G.head a ∉ part i :=
        fun h => Set.disjoint_left.mp (hdisj j i he) (hsub j hh) h
      exact ⟨fun h => hh' h.2, fun h => h.1 ht'⟩
  have hRank (a : A) (b : Bool) (he : (a, b) ∈ R.arcs) :
      rank (G.tail a) = rank (G.head a) := by
    have h := Walk.order_on_arc_of_closed rank R hMono (a, b) he
    cases b
    · exact h.symm
    · exact h
  have hn := G.cover_primary_no_exchange x f rank B part hf hmin R
    (fun a ha => hP a ((hr a).1 ha)) (fun a ha => (hAllowed a ha).choose_spec.2.2)
    hReverse hRank
  exact fun a ha => hn a ((hr a).2 ha)

end ATSP.Network

namespace ATSP.Network

variable {V A I : Type} (G : Network V A)

noncomputable def collapseCoverAtoms (atom : I → Set V) (v : V) : I ⊕ V :=
  if h : ∃ i, v ∈ atom i then .inl h.choose else .inr v

theorem collapse_inl {atom : I → Set V} {v : V} {i : I}
    (h : collapseCoverAtoms atom v = .inl i) : v ∈ atom i := by
  unfold collapseCoverAtoms at h
  split at h
  · rename_i he
    exact (Sum.inl.inj h) ▸ he.choose_spec
  · cases h

theorem collapse_inr {atom : I → Set V} {v w : V}
    (h : collapseCoverAtoms atom v = .inr w) : v = w := by
  unfold collapseCoverAtoms at h
  split at h
  · cases h
  · exact Sum.inr.inj h

private theorem uncontract_walk (atom : I → Set V) {s t : I ⊕ V}
    (P : (G.mapCoverVertices (collapseCoverAtoms atom)).Walk s t)
    (h : ∀ a ∈ P.arcs, ∃ v, collapseCoverAtoms atom (G.tail a) = .inr v)
    {u : V} (hu : collapseCoverAtoms atom u = s) :
    ∃ (v : V) (Q : G.Walk u v), collapseCoverAtoms atom v = t ∧ Q.arcs = P.arcs := by
  induction P generalizing u with
  | nil s =>
    exact ⟨u, .nil u, hu, rfl⟩
  | cons a P ih =>
    obtain ⟨v, hv⟩ := h a List.mem_cons_self
    have he : u = G.tail a := (collapse_inr (hu.trans hv)).trans (collapse_inr hv).symm
    subst u
    obtain ⟨w, Q, hw, hArc⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) rfl
    exact ⟨w, .cons a Q, hw, by simp [Walk.arcs, hArc]⟩

private theorem Walk.directedReach_of_walk {G : Network V A} {u v : V}
    (P : G.Walk u v) {F : A → ℕ} (h : ∀ a ∈ P.arcs, 0 < F a) :
    G.directedReach F u v := by
  induction P with
  | nil => exact .refl
  | cons a P ih =>
    have ha : G.directedReach F (G.tail a) (G.head a) :=
      Relation.ReflTransGen.single ⟨a, h a List.mem_cons_self, rfl, rfl⟩
    exact ha.trans (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Contract the chosen atoms simultaneously. A crossing lower cycle
would improve the primary witness objective. A cycle within a part
would give a lower excursion out of and back into that part's atom. -/
theorem cover_atoms_contraction_acyclic [Fintype A] [Fintype I]
    (x f : A → ℚ) (rank : V → ℕ) (B : Set V) (part atom : I → Set V)
    (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (hmin : ∀ p, G.Witness rank B (fun a => (x a : ℝ)) p →
      G.witnessBoundary part (fun a => (f a : ℝ)) ≤ G.witnessBoundary part p)
    (hAcyc : G.CoverAcyclic f Set.univ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hAtom : ∀ i, (atom i).Nonempty) (hsub : ∀ i, atom i ⊆ part i)
    (hrank : ∀ i u v, u ∈ part i → v ∈ part i → rank u = rank v)
    (hstrong : ∀ i u, u ∈ atom i → ∀ v, v ∈ atom i →
      G.directedReach (G.internalSupport (fun a => (x a : ℝ) - (f a : ℝ)) (atom i)) u v)
    (hExc : ∀ i u, u ∈ atom i → ∀ v, v ∈ atom i → ∀ P : G.Walk u v,
      P.vertices ⊆ part i → (∀ a ∈ P.arcs, 0 < f a) → P.vertices ⊆ atom i) :
    let q := collapseCoverAtoms atom
    let H := G.mapCoverVertices q
    H.CoverAcyclic (fun a => @ite ℚ (q (G.tail a) = q (G.head a)) (Classical.propDecidable _) 0 (f a)) Set.univ := by
  classical
  let q := collapseCoverAtoms atom
  let H := G.mapCoverVertices q
  let live (a : A) := @ite ℚ (q (G.tail a) = q (G.head a)) (Classical.propDecidable _) 0 (f a)
  let rep : I ⊕ V → V := Sum.elim (fun i => (hAtom i).choose) id
  have hRep (v : V) : rep (q v) = v ∨ ∃ i, rep (q v) ∈ atom i ∧ v ∈ atom i := by
    cases he : q v with
    | inr w =>
      exact Or.inl ((collapse_inr he).symm)
    | inl i =>
      exact Or.inr ⟨i, (hAtom i).choose_spec, collapse_inl he⟩
  have hAtomUnique {i j : I} {v : V} (hi : v ∈ part i) (hj : v ∈ part j) : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hdisj i j hn) hi hj
  have hIn (i : I) (v : V) : q v = .inl i ↔ v ∈ atom i := by
    refine ⟨collapse_inl, fun hv => ?_⟩
    change collapseCoverAtoms atom v = _
    unfold collapseCoverAtoms
    have he : ∃ j, v ∈ atom j := ⟨i, hv⟩
    rw [dif_pos he]
    exact congrArg Sum.inl (hAtomUnique (hsub _ he.choose_spec) (hsub _ hv))
  let inPart (i : I) : I ⊕ V → Prop := Sum.elim (· = i) (· ∈ part i)
  have inPart_eq (i : I) (v : V) : inPart i (q v) ↔ v ∈ part i := by
    cases he : q v with
    | inr w =>
      have h := collapse_inr he
      subst w
      rfl
    | inl j =>
      have hv := hsub _ (collapse_inl he)
      change j = i ↔ v ∈ part i
      exact ⟨fun h => h ▸ hv, fun h => hAtomUnique hv h⟩
  have livePos (a : A) (ha : 0 < live a) : 0 < f a ∧ q (G.tail a) ≠ q (G.head a) := by
    by_cases he : q (G.tail a) = q (G.head a)
    · simp [live, he] at ha
    · exact ⟨by simpa [live, he] using ha, he⟩
  change H.CoverAcyclic live Set.univ
  intro a ha _ _ hReturn
  obtain ⟨P, hp⟩ := Walk.exists_of_directedReach hReturn
  let C : H.Walk (H.tail a) (H.tail a) := .cons a P
  have hLive (b : A) (hb : b ∈ C.arcs) : 0 < live b := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact_mod_cast (H.internalSupport_pos.1 (hp b hb)).1
  have hPos (b : A) (hb : b ∈ C.arcs) : 0 < f b := (livePos b (hLive b hb)).1
  have hNoCross := G.contracted_lower_circuit_no_boundary
    (fun a => (x a : ℝ)) (fun a => (f a : ℝ)) rank B part atom hf hmin hdisj hsub hrank hstrong q rep hRep C
    (fun b hb => by exact_mod_cast hPos b hb)
  have hParts (i : I) (b : A) (hb : b ∈ C.arcs) (ht : inPart i (H.tail b)) :
      inPart i (H.head b) := by
    have h₁ := (inPart_eq i (G.tail b)).1 ht
    apply (inPart_eq i (G.head b)).2
    by_contra hn
    exact (hNoCross b hb i).2 ⟨by simpa using h₁, hn⟩
  by_cases hatom : ∃ b ∈ C.arcs, ∃ i, H.tail b = .inl i
  · obtain ⟨b, hb, i, hi⟩ := hatom
    obtain ⟨pre, post, hC, -⟩ := C.cut_at_arc hb
    let back := post.append pre
    have hBack (e : A) (he : e ∈ back.arcs) : e ∈ C.arcs := by
      rw [hC]
      rcases List.mem_append.mp (by simpa [back, Walk.arcs_append] using he) with he | he
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      · exact List.mem_append_left _ he
    obtain ⟨Q, hNodup, hSublist⟩ := back.simple_sublist
    have hQC (e : A) (he : e ∈ Q.arcs) : e ∈ C.arcs := hBack e (hSublist.subset he)
    have ht : G.tail b ∈ atom i := (hIn _ _).1 hi
    have hHead : inPart i (H.head b) := hParts i b hb ((inPart_eq i (G.tail b)).2 (hsub i ht))
    have hInside {u v : I ⊕ V} (Q : H.Walk u v) (hu : inPart i u)
        (hQ : ∀ e ∈ Q.arcs, e ∈ C.arcs) : ∀ w ∈ Q.vertices, inPart i w := by
      induction Q with
      | nil _ =>
        intro w hw
        have he : w = _ := hw
        exact he ▸ hu
      | cons e P ih =>
        intro w hw
        rcases hw with he | hw
        · exact he ▸ hu
        · exact ih (hParts i e (hQ e List.mem_cons_self) hu)
            (fun b hb => hQ b (List.mem_cons_of_mem _ hb)) w hw
    have hQInside := hInside Q hHead hQC
    have hSingleton (e : A) (he : e ∈ Q.arcs) :
        ∃ v, q (G.tail e) = .inr v := by
      cases h : H.tail e with
      | inr v => exact ⟨v, h⟩
      | inl j =>
        have hm := hQInside (H.tail e) (Q.endpoints_mem he).1
        rw [h] at hm
        change j = i at hm
        subst j
        exact (Q.no_arc_from_endpoint hNodup e he (h.trans hi.symm)).elim
    obtain ⟨v, Q', hEnd, hArcs⟩ := G.uncontract_walk atom Q hSingleton (u := G.head b) rfl
    let D : G.Walk (G.tail b) v := .cons b Q'
    have hv : v ∈ atom i := (hIn _ _).1 (hEnd.trans hi)
    have hDc (e : A) (he : e ∈ D.arcs) : e ∈ C.arcs := by
      rcases List.mem_cons.mp he with rfl | he
      · exact hb
      · exact hQC e (hArcs ▸ he)
    have hD : D.vertices ⊆ part i := by
      apply D.vertices_subset (hsub i hv)
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hsub i ht
      · exact (inPart_eq i (G.tail e)).1 (hQInside _ (Q.endpoints_mem (hArcs ▸ he)).1)
    have hcontra := hExc i _ ht v hv D hD (fun e he => hPos e (hDc e he))
      (show G.head b ∈ D.vertices from Or.inr Q'.start_mem)
    exact (livePos b (hLive b hb)).2 (hi.trans ((hIn _ _).2 hcontra).symm)
  · have hSingleton (e : A) (he : e ∈ C.arcs) : ∃ v, q (G.tail e) = .inr v := by
      cases h : H.tail e with
      | inr v => exact ⟨v, h⟩
      | inl i => exact (hatom ⟨e, he, i, h⟩).elim
    obtain ⟨v, Q, hv, harcs⟩ := G.uncontract_walk atom P
      (fun e he => hSingleton e (List.mem_cons_of_mem _ he)) (u := G.head a) rfl
    obtain ⟨w, hw⟩ := hSingleton a List.mem_cons_self
    have he : v = G.tail a := (collapse_inr (hv.trans hw)).trans (collapse_inr hw).symm
    subst v
    apply hAcyc a (hPos a List.mem_cons_self) (Set.mem_univ _) (Set.mem_univ _)
    apply Q.directedReach_of_walk
    intro e he
    have h := hPos e (List.mem_cons_of_mem _ (harcs ▸ he))
    exact G.internalSupport_pos.2 ⟨by exact_mod_cast h, Set.mem_univ _, Set.mem_univ _⟩

end ATSP.Network
