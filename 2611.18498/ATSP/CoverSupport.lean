import ATSP.CoverContraction
import ATSP.CoverRoundPaths

open scoped BigOperators
open Classical

namespace ATSP.Network

theorem Walk.map_reach {V A U E : Type} {K : Network U E} {G : Network V A}
    {x : A → ℕ} {u v : U} (P : K.Walk u v) (f : U → V)
    (h : ∀ e ∈ P.arcs, G.directedReach x (f (K.tail e)) (f (K.head e))) :
    G.directedReach x (f u) (f v) := by
  induction P with
  | nil => exact .refl
  | cons e P ih =>
    exact (h e List.mem_cons_self).trans (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem Walk.closed_head {U E : Type} {K : Network U E} {u w : U} (P : K.Walk u u)
    (hw : w ∈ P.vertices) (hne : P.arcs ≠ []) :
    ∃ e ∈ P.arcs, K.head e = w := by
  have h {s t : U} (Q : K.Walk s t) (hw : w ∈ Q.vertices) :
      w = s ∨ ∃ e ∈ Q.arcs, K.head e = w := by
    induction Q with
    | nil _ => exact Or.inl hw
    | cons e Q ih =>
      rcases hw with he | hw
      · exact Or.inl he
      · rcases ih hw with he | ⟨a, ha, hh⟩
        · exact Or.inr ⟨e, List.mem_cons_self, he.symm⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hh⟩
  rcases h P hw with rfl | h
  · obtain ⟨e, pre, he, hArc, -⟩ := P.snoc_decompose hne
    exact ⟨e, hArc.symm ▸ List.mem_append_right _ (by simp), he⟩
  · exact h

section Rerouted

variable {V A I X : Type} [Fintype I] (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)
local notation "E" => (L × Bool × Bool) ⊕ I
local notation "U" => (V × Bool) ⊕ (I × Bool)

def coverLayer : U → Bool := Sum.elim Prod.snd Prod.snd

theorem rerouted_layer (W : I → Set V) (u : V × Bool) (flag : Bool) :
    coverLayer (reroutedEndpoint (coverOwner W) u flag) = u.2 := by
  cases flag
  · rfl
  · cases he : coverOwner W u with
    | none => simp [reroutedEndpoint, coverLayer, he]
    | some ib =>
      obtain ⟨i, b⟩ := ib
      simpa [reroutedEndpoint, coverLayer, he] using (coverOwner_mem he).2.symm

/-- A rounded lower circuit cannot cross the contracted witness,
cannot pass through an auxiliary, and cannot stay inside a region
where internal lower cycles have been cancelled. -/
theorem rounded_lower_no_circuit
    (W : I → Set V) (q : V → X) (aux : I → X) (f lo : A → ℚ)
    (Y : E → ℕ)
    (hAcyc : G.CoverAcyclic f Set.univ)
    (hContract : (G.mapCoverVertices q).CoverAcyclic
      (fun a => @ite ℚ (q (G.tail a) = q (G.head a)) (Classical.propDecidable _) 0 (f a)) Set.univ)
    (hCut : ∀ a, q (G.tail a) ≠ q (G.head a) → lo a = f a)
    (hOld : ∀ a, (∀ i, G.tail a ∉ W i) → lo a = f a)
    (hFiber : ∀ u v, q u = q v → ((∃ i, u ∈ W i) ↔ (∃ i, v ∈ W i)))
    (hUse : ∀ a t b, 0 < Y (.inl (.inl (a, false), t, b)) → 0 < lo a)
    (hMode : ∀ i, (∀ v, q v = aux i ↔ v ∈ W i) ∨
      ∀ e : L × Bool × Bool, (G.coverSplit.coverRerouted (coverOwner W)).head (.inl e) = .inr (i, false) →
        Y (.inl e) = 0)
    (hPort : ∀ i a t b, 0 < Y (.inl (.inl (a, false), t, b)) →
      ((G.coverSplit.coverRerouted (coverOwner W)).head (.inl (.inl (a, false), t, b)) = .inr (i, false) →
        G.enters (W i) a) ∧
      ((G.coverSplit.coverRerouted (coverOwner W)).tail (.inl (.inl (a, false), t, b)) = .inr (i, false) →
        G.enters (W i)ᶜ a))
    (hClean : ∀ e, 0 < Y e →
      (∃ v : V, (∃ i, v ∈ W i) ∧ (G.coverSplit.coverRerouted (coverOwner W)).tail e = .inl (v, false)) →
      (∃ v : V, (∃ i, v ∈ W i) ∧ (G.coverSplit.coverRerouted (coverOwner W)).head e = .inl (v, false)) →
      ¬(G.coverSplit.coverRerouted (coverOwner W)).directedReach
        ((G.coverSplit.coverRerouted (coverOwner W)).internalSupport (fun e => (Y e : ℝ))
          {u | ∃ v : V, (∃ i, v ∈ W i) ∧ u = .inl (v, false)})
        ((G.coverSplit.coverRerouted (coverOwner W)).head e) ((G.coverSplit.coverRerouted (coverOwner W)).tail e)) :
    let R := G.coverSplit.coverRerouted (coverOwner W)
    ∀ u : U, ∀ P : R.Walk u u, (∀ e ∈ P.arcs, 0 < Y e) →
      (∀ v ∈ P.vertices, coverLayer v = false) → P.arcs = [] := by
  classical
  let R := G.coverSplit.coverRerouted (coverOwner W)
  let H := G.mapCoverVertices q
  let w (a : A) := @ite ℚ (q (G.tail a) = q (G.head a)) (Classical.propDecidable _) 0 (f a)
  let qr : U → X := Sum.elim (fun v => q v.1) (fun ib => aux ib.1)
  let clean : Set U := {u | ∃ v : V, (∃ i, v ∈ W i) ∧ u = .inl (v, false)}
  change ∀ u, ∀ P : R.Walk u u, _ → _ → _
  intro u P hPos hLower
  by_contra hNonempty
  have lowEdge (e : E) (he : e ∈ P.arcs) : ∃ a t b, e = .inl (.inl (a, false), t, b) := by
    have ht := hLower _ (P.endpoints_mem he).1
    have hh := hLower _ (P.endpoints_mem he).2
    rcases e with ⟨e, t, b⟩ | i
    · change coverLayer (reroutedEndpoint (coverOwner W) (G.coverSplit.tail e) t) = false at ht
      change coverLayer (reroutedEndpoint (coverOwner W) (G.coverSplit.head e) b) = false at hh
      rw [rerouted_layer] at ht hh
      rcases e with ⟨a, d⟩ | ⟨v, d⟩
      · change d = false at ht
        subst d
        exact ⟨a, t, b, rfl⟩
      · change d = false at ht
        subst d
        cases hh
    · cases ht
  have auxFiber (i : I) (b : Bool) (hv : Sum.inr (i, b) ∈ P.vertices) :
      ∀ v, q v = aux i ↔ v ∈ W i := by
    have hb : b = false := hLower _ hv
    subst b
    rcases hMode i with h | h
    · exact h
    · obtain ⟨e, he, hh⟩ := P.closed_head hv hNonempty
      obtain ⟨a, t, b, rfl⟩ := lowEdge e he
      exact False.elim ((hPos _ he).ne' (h _ hh))
  have mapEndpoint (v : V) (b : Bool) (d : U) (flag : Bool) (hd : d ∈ P.vertices)
      (he : reroutedEndpoint (coverOwner W) (v, b) flag = d) : qr d = q v := by
    cases d with
    | inl p => exact congrArg (fun w : V × Bool => q w.1) (reroutedEndpoint_old he).symm
    | inr ib =>
      obtain ⟨i, t⟩ := ib
      have hv := (coverOwner_mem (reroutedEndpoint_aux he)).1
      exact ((auxFiber i t hd v).2 hv).symm
  have qEdge (a : A) (t b : Bool) (he : (.inl (.inl (a, false), t, b) : E) ∈ P.arcs) :
      qr (R.tail (.inl (.inl (a, false), t, b))) = q (G.tail a) ∧
      qr (R.head (.inl (.inl (a, false), t, b))) = q (G.head a) :=
    ⟨mapEndpoint _ false _ t (P.endpoints_mem he).1 rfl,
      mapEndpoint _ false _ b (P.endpoints_mem he).2 rfl⟩
  have qReach {s t : U} (Q : R.Walk s t) (h : ∀ e ∈ Q.arcs, e ∈ P.arcs) :
      H.directedReach (H.internalSupport (fun a => (w a : ℝ)) Set.univ) (qr s) (qr t) := by
    apply Q.map_reach qr
    intro e he
    obtain ⟨a, t, b, rfl⟩ := lowEdge e (h e he)
    obtain ⟨ht, hh⟩ := qEdge a t b (h _ he)
    rw [ht, hh]
    by_cases hq : q (G.tail a) = q (G.head a)
    · rw [hq]
      exact .refl
    · have hf : 0 < f a := hCut a hq ▸ hUse a t b (hPos _ (h _ he))
      apply Relation.ReflTransGen.single
      refine ⟨a, H.internalSupport_pos.2 ⟨?_, Set.mem_univ _, Set.mem_univ _⟩, rfl, rfl⟩
      exact_mod_cast (show 0 < w a from by simpa [w, hq] using hf)
  have noCross (a : A) (t b : Bool) (he : (.inl (.inl (a, false), t, b) : E) ∈ P.arcs) :
      q (G.tail a) = q (G.head a) := by
    by_contra hq
    have hf : 0 < f a := hCut a hq ▸ hUse a t b (hPos _ he)
    have hw : 0 < w a := by simpa [w, hq] using hf
    obtain ⟨pre, post, hArc, -⟩ := P.cut_at_arc he
    have hAll (e : E) (he : e ∈ (post.append pre).arcs) : e ∈ P.arcs := by
      rw [hArc]
      rw [Walk.arcs_append] at he
      rcases List.mem_append.mp he with hp | hp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      · exact List.mem_append_left _ hp
    have h := qReach (post.append pre) hAll
    obtain ⟨ht, hh⟩ := qEdge a t b he
    rw [ht, hh] at h
    exact hContract a hw (Set.mem_univ _) (Set.mem_univ _) h
  have oldVertex (v : U) (hv : v ∈ P.vertices) : ∃ w, v = .inl (w, false) := by
    cases v with
    | inl p =>
      obtain ⟨w, b⟩ := p
      have hb : b = false := hLower _ hv
      exact ⟨w, by rw [hb]⟩
    | inr ib =>
      obtain ⟨i, b⟩ := ib
      have hb : b = false := hLower _ hv
      subst b
      obtain ⟨e, he, hh⟩ := P.closed_head hv hNonempty
      obtain ⟨a, t, b, rfl⟩ := lowEdge e he
      have h := (hPort i a t b (hPos _ he)).1 hh
      have hEq := noCross a t b he
      have hF := auxFiber i false hv
      exact (h.1 ((hF _).1 (hEq.trans ((hF _).2 h.2)))).elim
  have qAll (v : U) (hv : v ∈ P.vertices) : qr v = qr u := by
    have h (Q : R.Walk u u) (h₁ : ∀ e ∈ Q.arcs, qr (R.tail e) = qr (R.head e))
        {s : U} (hs : s ∈ Q.vertices) : qr s = qr u := by
      have h₂ {a b : U} (S : R.Walk a b)
          (hS : ∀ e ∈ S.arcs, qr (R.tail e) = qr (R.head e)) :
          ∀ t ∈ S.vertices, qr t = qr a := by
        induction S with
        | nil a =>
          intro t ht
          have he : t = a := ht
          rw [he]
        | cons e S ih =>
          intro t ht
          rcases ht with he | ht
          · exact congrArg qr he
          · exact (ih (fun b hb => hS b (List.mem_cons_of_mem _ hb)) t ht).trans
              (hS e List.mem_cons_self).symm
      exact h₂ Q h₁ s hs
    apply h P _ hv
    intro e he
    obtain ⟨a, t, b, rfl⟩ := lowEdge e he
    obtain ⟨ht, hh⟩ := qEdge a t b he
    exact ht.trans ((noCross a t b he).trans hh.symm)
  obtain ⟨root, hRoot⟩ := oldVertex u P.start_mem
  have hOldEq (e : E) (he : e ∈ P.arcs) :
      ∃ a t b, e = .inl (.inl (a, false), t, b) ∧
        R.tail e = .inl (G.tail a, false) ∧ R.head e = .inl (G.head a, false) := by
    obtain ⟨a, t, b, rfl⟩ := lowEdge e he
    obtain ⟨s, hs⟩ := oldVertex _ (P.endpoints_mem he).1
    obtain ⟨v, hv⟩ := oldVertex _ (P.endpoints_mem he).2
    exact ⟨a, t, b, rfl, hs.trans (congrArg Sum.inl (reroutedEndpoint_old hs).symm),
      hv.trans (congrArg Sum.inl (reroutedEndpoint_old hv).symm)⟩
  have inFiber (v : V) (hv : (.inl (v, false) : U) ∈ P.vertices) :
      (∃ i, v ∈ W i) ↔ (∃ i, root ∈ W i) :=
    hFiber v root ((qAll _ hv).trans (congrArg qr hRoot))
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hNonempty
  obtain ⟨a, t, b, rfl, ht, hh⟩ := hOldEq e he
  obtain ⟨pre, post, hArc, -⟩ := P.cut_at_arc he
  let back := post.append pre
  have hBack (e : E) (he : e ∈ back.arcs) : e ∈ P.arcs := by
    rw [hArc]
    change e ∈ (post.append pre).arcs at he
    rw [Walk.arcs_append] at he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
    · exact List.mem_append_left _ he
  by_cases hin : ∃ i, root ∈ W i
  · have hm (v : U) (hv : v ∈ P.vertices) : v ∈ clean := by
      obtain ⟨w, rfl⟩ := oldVertex v hv
      exact ⟨w, (inFiber w hv).2 hin, rfl⟩
    refine hClean _ (hPos _ he) ?_ ?_ (back.map_reach id ?_)
    · obtain ⟨v, hv, he⟩ := hm _ (P.endpoints_mem he).1
      exact ⟨v, hv, he⟩
    · obtain ⟨v, hv, he⟩ := hm _ (P.endpoints_mem he).2
      exact ⟨v, hv, he⟩
    · intro a ha
      have h := hBack a ha
      exact Relation.ReflTransGen.single ⟨a, R.internalSupport_pos.2
        ⟨by exact_mod_cast hPos a h, hm _ (P.endpoints_mem h).1, hm _ (P.endpoints_mem h).2⟩, rfl, rfl⟩
  · have stable (a : A) (t b : Bool) (he : (.inl (.inl (a, false), t, b) : E) ∈ P.arcs)
        (ht : R.tail (.inl (.inl (a, false), t, b)) = .inl (G.tail a, false)) : 0 < f a := by
      have hm := inFiber (G.tail a) (ht ▸ (P.endpoints_mem he).1)
      exact hOld a (fun i h => hin (hm.1 ⟨i, h⟩)) ▸ hUse a t b (hPos _ he)
    let π : U → V := Sum.elim Prod.fst (fun _ => root)
    have hback : G.directedReach (G.internalSupport (fun a => (f a : ℝ)) Set.univ)
        (π (R.head (.inl (.inl (a, false), t, b)))) (π (R.tail (.inl (.inl (a, false), t, b)))) := by
      apply back.map_reach π
      intro e he
      have he' := hBack e he
      obtain ⟨d, t, b, rfl, ht, hh⟩ := hOldEq e he'
      rw [ht, hh]
      exact Relation.ReflTransGen.single
        ⟨d, G.internalSupport_pos.2 ⟨by exact_mod_cast stable d t b he' ht, Set.mem_univ _, Set.mem_univ _⟩,
          rfl, rfl⟩
    rw [ht, hh] at hback
    exact hAcyc a (stable a t b he ht) (Set.mem_univ _) (Set.mem_univ _) hback

end Rerouted
end ATSP.Network

namespace ATSP.Network

theorem Walk.closed_enters_of_visits {V A : Type} {G : Network V A} {u : V}
    (P : G.Walk u u) {W : Set V} (hin : (P.vertices ∩ W).Nonempty)
    (hout : (P.vertices \ W).Nonempty) :
    ∃ a ∈ P.arcs, G.enters W a := by
  by_cases hu : u ∈ W
  · exact P.has_entering_arc hu hout
  · obtain ⟨v, hv, hW⟩ := hin
    obtain ⟨pre, post, hArc, -, -⟩ := P.split_at_vertex hv
    obtain ⟨a, ha, he⟩ := pre.has_entering_arc hW ⟨u, pre.start_mem, hu⟩
    exact ⟨a, hArc.symm ▸ List.mem_append_left _ ha, he⟩

theorem circuit_count_le {V A : Type} {G : Network V A} {C : List G.Circuit}
    {P : G.Circuit} (h : P ∈ C) (a : A) :
    P.counts a ≤ (C.map Circuit.counts).sum a := by
  induction C with
  | nil => cases h
  | cons Q Cs ih =>
    rcases List.mem_cons.mp h with rfl | hp
    · exact Nat.le_add_right ..
    · exact (ih hp).trans (Nat.le_add_left ..)

theorem circuit_of_positive {V A : Type} {G : Network V A} (C : List G.Circuit) (a : A)
    (h : 0 < (C.map Circuit.counts).sum a) :
    ∃ P ∈ C, a ∈ P.2.arcs := by
  induction C with
  | nil => cases h
  | cons P C ih =>
    change 0 < P.counts a + (C.map Circuit.counts).sum a at h
    by_cases hp : 0 < P.counts a
    · exact ⟨P, List.mem_cons_self, (P.2.counts_pos _).1 hp⟩
    · obtain ⟨Q, hQ, ha⟩ := ih (by omega)
      exact ⟨Q, List.mem_cons_of_mem _ hQ, ha⟩

/-- A circuit with both an inside and an outside port still crosses
that shore after restoration and projection. -/
theorem restored_circuit_crossing {V A U E : Type} [Fintype A]
    (G : Network V A) (R : Network U E)
    (before : List R.Circuit) (after : List G.coverSplit.Circuit) (port : U → V × Bool)
    (hAfter : List.Forall₂ (fun (P : R.Circuit) (Q : G.coverSplit.Circuit) =>
      Q.1 = port P.1 ∧ ∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) before after)
    (W : Set V) (P : R.Circuit) (hP : P ∈ before)
    (hin : ∃ v ∈ P.2.vertices, (port v).1 ∈ W)
    (hout : ∃ v ∈ P.2.vertices, (port v).1 ∉ W) :
    0 < G.incoming (coverProjection (after.map Circuit.counts).sum) W := by
  classical
  have hex : ∃ Q ∈ after, ∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices := by
    induction hAfter with
    | nil => cases hP
    | cons h _ ih =>
      rcases List.mem_cons.mp hP with rfl | hp
      · exact ⟨_, List.mem_cons_self, h.2⟩
      · obtain ⟨Q, hQ, he⟩ := ih hp
        exact ⟨Q, List.mem_cons_of_mem _ hQ, he⟩
  obtain ⟨Q, hQ, hkeep⟩ := hex
  obtain ⟨v, hv, hV⟩ := hin
  obtain ⟨w, hw, hW⟩ := hout
  obtain ⟨e, he, hCross⟩ := Q.2.closed_enters_of_visits (W := Prod.fst ⁻¹' W)
    ⟨port v, hkeep v hv, hV⟩ ⟨port w, hkeep w hw, hW⟩
  rcases e with ⟨a, b⟩ | ⟨v, b⟩
  · have hpos := ((Q.2.counts_pos _).2 he).trans_le (circuit_count_le hQ (.inl (a, b)))
    have hf : 0 < coverProjection (after.map Circuit.counts).sum a := by
      unfold coverProjection
      cases b <;> omega
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ _, ?_⟩
    exact (if_pos (show G.enters W a from hCross)).symm ▸ hf
  · exact (hCross.1 hCross.2).elim

theorem Walk.circuit_one_layer {U E : Type} {R : Network U E} {u : U}
    (P : R.Walk u u) (layer : U → Bool)
    (h : ∀ e ∈ P.arcs, layer (R.tail e) = false → layer (R.head e) = false) :
    ∀ v ∈ P.vertices, layer v = layer u := by
  have hm (e : E) (he : e ∈ P.arcs) : (!layer (R.tail e)).toNat ≤ (!layer (R.head e)).toNat := by
    cases ht : layer (R.tail e)
    · rw [h e he ht]
    · exact Nat.zero_le _
  have he (e : E) (he : e ∈ P.arcs) : layer (R.tail e) = layer (R.head e) := by
    have hs := P.order_on_arc_of_closed (fun u => (!layer u).toNat) hm e he
    cases hT : layer (R.tail e) <;> cases hH : layer (R.head e) <;> simp_all only [Bool.not_true,
      Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.zero_ne_one]
  have go {s t : U} (Q : R.Walk s t)
      (he : ∀ e ∈ Q.arcs, layer (R.tail e) = layer (R.head e)) :
      ∀ v ∈ Q.vertices, layer v = layer s := by
    induction Q with
    | nil _ =>
      intro v hv
      exact congrArg layer (show v = _ from hv)
    | cons e Q ih =>
      intro v hv
      rcases hv with hv | hv
      · exact congrArg layer hv
      · exact (ih (fun b hb => he b (List.mem_cons_of_mem _ hb)) v hv).trans (he e List.mem_cons_self).symm
  exact go P he

end ATSP.Network

namespace ATSP.Network

variable {V A I : Type} [Fintype I] (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)
local notation "E" => (L × Bool × Bool) ⊕ I
local notation "U" => (V × Bool) ⊕ (I × Bool)

/-- A forced gate cannot be supplied by a closed upper walk confined
to a part whose upper probe is acyclic. -/
theorem rounded_upper_confined_no_circuit (W : I → Set V) (S : Set V)
    (p : A → ℚ) (Y : E → ℕ)
    (hAcyc : G.CoverAcyclic p S)
    (hUse : ∀ a t b, G.tail a ∈ S → G.head a ∈ S →
      0 < Y (.inl (.inl (a, true), t, b)) → 0 < p a) :
    let R := G.coverSplit.coverRerouted (coverOwner W)
    ∀ u : U, ∀ P : R.Walk u u, (∀ e ∈ P.arcs, 0 < Y e) →
      (∀ v ∈ P.vertices, ∃ w ∈ S, v = .inl (w, true)) → P.arcs = [] := by
  let R := G.coverSplit.coverRerouted (coverOwner W)
  change ∀ u, ∀ P : R.Walk u u, _ → _ → _
  intro u P hPos hOld
  by_contra hNonempty
  have upperEdge (e : E) (he : e ∈ P.arcs) :
      ∃ a t b, e = .inl (.inl (a, true), t, b) ∧
        R.tail e = .inl (G.tail a, true) ∧ R.head e = .inl (G.head a, true) ∧
        G.tail a ∈ S ∧ G.head a ∈ S := by
    obtain ⟨v, hv, ht⟩ := hOld _ (P.endpoints_mem he).1
    obtain ⟨w, hw, hh⟩ := hOld _ (P.endpoints_mem he).2
    rcases e with ⟨e, t, b⟩ | i
    · have hT : G.coverSplit.tail e = (v, true) := reroutedEndpoint_old ht
      have hH : G.coverSplit.head e = (w, true) := reroutedEndpoint_old hh
      rcases e with ⟨a, d⟩ | ⟨x, d⟩
      · have hd : d = true := congrArg Prod.snd hT
        subst d
        have hTv : G.tail a = v := congrArg Prod.fst hT
        have hHw : G.head a = w := congrArg Prod.fst hH
        subst v
        subst w
        exact ⟨a, t, b, rfl, ht, hh, hv, hw⟩
      · have hd : d = true := congrArg Prod.snd hT
        subst d
        cases hH
    · cases ht
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hNonempty
  obtain ⟨a, t, b, rfl, ht, hh, hT, hH⟩ := upperEdge e he
  obtain ⟨pre, post, hArc, -⟩ := P.cut_at_arc he
  let back := post.append pre
  have hBack (d : E) (hd : d ∈ back.arcs) : d ∈ P.arcs := by
    rw [hArc]
    change d ∈ (post.append pre).arcs at hd
    rw [Walk.arcs_append] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
    · exact List.mem_append_left _ hd
  let π : U → V := Sum.elim Prod.fst (fun _ => G.tail a)
  have hReach := back.map_reach (G := G)
    (x := G.internalSupport (fun a => (p a : ℝ)) S) π (fun d hd => by
    have h := hBack d hd
    obtain ⟨a, t, b, rfl, ht, hh, hT, hH⟩ := upperEdge d h
    rw [ht, hh]
    exact Relation.ReflTransGen.single
      ⟨a, G.internalSupport_pos.2 ⟨by exact_mod_cast hUse a t b hT hH (hPos _ h), hT, hH⟩,
        rfl, rfl⟩)
  rw [hh, ht] at hReach
  exact hAcyc a (hUse a t b hT hH (hPos _ he)) hT hH hReach

end ATSP.Network
