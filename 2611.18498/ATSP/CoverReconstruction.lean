import ATSP.CoverFinish
import ATSP.CoverPrice

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} (G : Network V A)

def liftCoverWalk (b : Bool) : {u v : V} → G.Walk u v → G.coverSplit.Walk (u, b) (v, b)
  | _, _, .nil u => .nil (u, b)
  | _, _, .cons a P => Walk.cons (G := G.coverSplit) (.inl (a, b)) (liftCoverWalk b P)

theorem liftCoverWalk_arcs (b : Bool) {u v : V} (P : G.Walk u v) :
    (G.liftCoverWalk b P).arcs = P.arcs.map (fun a => .inl (a, b)) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    simp only [liftCoverWalk, Walk.arcs, List.map_cons]
    exact congrArg (Sum.inl (a, b) :: ·) ih

theorem liftCoverWalk_cost [Fintype V] [Fintype A] (c : A → ℝ) (b : Bool)
    {u v : V} (P : G.Walk u v) :
    multisetCost (coverSplitCost c) (G.liftCoverWalk b P).counts = multisetCost c P.counts := by
  simp only [Walk.cost_eq_sum]
  induction P with
  | nil => rfl
  | cons a P ih =>
    simp only [liftCoverWalk, Walk.arcs, List.map_cons, List.sum_cons, coverSplitCost]
    exact congrArg (c a + ·) ih

private theorem singleton_walk_cost {E U : Type} [Fintype E] (K : Network U E) (c : E → ℝ) (e : E) :
    multisetCost c (Walk.cons e (Walk.nil (K.head e))).counts = c e := by
  simp [Walk.cost_eq_sum, Walk.arcs]

section Restore

variable [Fintype V] [Fintype A] {I : Type} [Fintype I]

local notation "L" => (A × Bool) ⊕ (V × Bool)
local notation "E" => (L × Bool × Bool) ⊕ I

noncomputable def coverRepairLabels
    (owner : V × Bool → Option (I × Bool))
    (entry exit : I → L × Bool × Bool)
    (repair : ∀ i, G.Walk (G.coverSplit.head (entry i).1).1 (G.coverSplit.tail (exit i).1).1) :
    E → List L
  | .inl (e, t, _) =>
    ((reroutedEndpoint owner (G.coverSplit.tail e) t).elim (fun _ => [])
      (fun ib => (repair ib.1).arcs.map (fun a => .inl (a, ib.2)))) ++ [e]
  | .inr i => [.inr ((G.coverSplit.head (entry i).1).1, true)]

/-- The labels and simple paths used to restore a rounded cover. -/
structure CoverRepairTrace (W : I → Set V) (Y : E → ℕ)
    (before : List (G.coverSplit.coverRerouted (coverOwner W)).Circuit)
    (after : List G.coverSplit.Circuit) where
  entry : I → L × Bool × Bool
  exit : I → L × Bool × Bool
  entryPort : ∀ i, IntegralAuxiliaryPort Y
    (fun e => (G.coverSplit.coverRerouted (coverOwner W)).head (.inl e)) i (entry i)
  exitPort : ∀ i, IntegralAuxiliaryPort Y
    (fun e => (G.coverSplit.coverRerouted (coverOwner W)).tail (.inl e)) i (exit i)
  repair : ∀ i, G.Walk (G.coverSplit.head (entry i).1).1 (G.coverSplit.tail (exit i).1).1
  inside : ∀ i, (repair i).vertices ⊆ W i
  simple : ∀ i, (repair i).vertexList.Nodup
  labels : List.Forall₂
    (fun (P : (G.coverSplit.coverRerouted (coverOwner W)).Circuit) (Q : G.coverSplit.Circuit) =>
      Q.2.arcs = P.2.arcs.flatMap
        (fun e => if 0 < Y e then G.coverRepairLabels (coverOwner W) entry exit repair e else []))
    before after

/-- Restore each rounded auxiliary visit at its actual incoming port.
On an outgoing arc the repair precedes the original label. Moving
the incoming price to the outgoing arc is a vertex potential, so the
integral cost bound survives the substitution. -/
theorem restore_rerouted_cover
    (owner : V × Bool → Option (I × Bool)) (Y : E → ℕ)
    (hY : ((G.coverSplit).coverRerouted owner).Balanced Y)
    (hOwner : ∀ u i b, owner u = some (i, b) → u.2 = b)
    (hHead : ∀ e : L × Bool × Bool, 0 < Y (.inl e) → e.2.2 = true → (owner ((G.coverSplit).head e.1)).isSome)
    (hTail : ∀ e : L × Bool × Bool, 0 < Y (.inl e) → e.2.1 = true → (owner ((G.coverSplit).tail e.1)).isSome)
    (entry exit : I → L × Bool × Bool)
    (hEntry : ∀ i b e, 0 < Y (.inl e) →
      ((G.coverSplit).coverRerouted owner).head (.inl e) = .inr (i, b) → e = entry i)
    (hExit : ∀ i b e, 0 < Y (.inl e) →
      ((G.coverSplit).coverRerouted owner).tail (.inl e) = .inr (i, b) → e = exit i)
    (c : A → ℝ) (headPrice tailPrice : L → ℝ)
    (repair : ∀ i, G.Walk ((G.coverSplit).head (entry i).1).1 ((G.coverSplit).tail (exit i).1).1)
    (hRepair : ∀ i, multisetCost c (repair i).counts ≤ headPrice (entry i).1 + tailPrice (exit i).1) :
    let port : (V × Bool) ⊕ (I × Bool) → V × Bool := fun v =>
      v.elim id (fun ib => (((G.coverSplit).head (entry ib.1).1).1, ib.2))
    ∃ (before : List ((G.coverSplit).coverRerouted owner).Circuit) (after : List (G.coverSplit).Circuit),
      Y = (before.map Circuit.counts).sum ∧
      List.Forall₂ (fun (P : ((G.coverSplit).coverRerouted owner).Circuit) (Q : (G.coverSplit).Circuit) =>
        Q.1 = port P.1 ∧ ∀ v ∈ P.2.vertices, port v ∈ Q.2.vertices) before after ∧
      List.Forall₂ (fun (P : (G.coverSplit.coverRerouted owner).Circuit) (Q : G.coverSplit.Circuit) =>
        Q.2.arcs = P.2.arcs.flatMap (fun e => if 0 < Y e then G.coverRepairLabels owner entry exit repair e else []))
        before after ∧
      List.Forall₂ (fun (P : (G.coverSplit.coverRerouted owner).Circuit) (Q : G.coverSplit.Circuit) =>
        (P.2.vertexList.map port).Sublist Q.2.vertexList) before after ∧
      (G.coverSplit).Balanced (after.map Circuit.counts).sum ∧
      multisetCost (coverSplitCost c) (after.map Circuit.counts).sum ≤
        multisetCost (coverReroutedCost (coverSplitCost c) tailPrice headPrice) Y := by
  classical
  let R := (G.coverSplit).coverRerouted owner
  let port : (V × Bool) ⊕ (I × Bool) → V × Bool := fun v =>
    v.elim id (fun ib => (((G.coverSplit).head (entry ib.1).1).1, ib.2))
  let potential : (V × Bool) ⊕ (I × Bool) → ℝ := fun v =>
    v.elim (fun _ => 0) (fun ib => headPrice (entry ib.1).1)
  let price := coverReroutedCost (I := I) (coverSplitCost c) tailPrice headPrice
  let adj (e : E) := price e + potential (R.tail e) - potential (R.head e)
  have transport {u v u' v' : V × Bool} (P : (G.coverSplit).Walk u v) (hu : u = u') (hv : v = v')
      {bound : ℝ} (hc : multisetCost (coverSplitCost c) P.counts ≤ bound) :
      ∃ Q : (G.coverSplit).Walk u' v',
        multisetCost (coverSplitCost c) Q.counts ≤ bound ∧ Q.arcs = P.arcs := by
    subst u'
    subst v'
    exact ⟨P, hc, rfl⟩
  have chooseRoute (e : E) (he : 0 < Y e) :
      ∃ Q : (G.coverSplit).Walk (port (R.tail e)) (port (R.head e)),
        multisetCost (coverSplitCost c) Q.counts ≤ adj e ∧
        Q.arcs = G.coverRepairLabels owner entry exit repair e := by
    rcases e with ⟨e, a, b⟩ | i
    · let q := (e, a, b)
      have hHeadData : port (R.head (.inl q)) = (G.coverSplit).head e ∧
          potential (R.head (.inl q)) = (if b then headPrice e else 0) := by
        cases b
        · exact ⟨rfl, rfl⟩
        · cases hw : owner ((G.coverSplit).head e) with
          | none => simpa [q, hw] using hHead q he rfl
          | some ib =>
            obtain ⟨i, b⟩ := ib
            have hn : R.head (.inl q) = .inr (i, b) := by
              simp [R, q, coverRerouted, reroutedEndpoint, hw]
            have hq := hEntry i b q he hn
            have hEq : e = (entry i).1 := congrArg Prod.fst hq
            rw [hn]
            refine ⟨Prod.ext ?_ (hOwner _ i b hw).symm, ?_⟩
            · exact congrArg (fun e : L => ((G.coverSplit).head e).1) hEq.symm
            · exact congrArg headPrice hEq.symm
      have hHeadEq := hHeadData.1
      have hHeadPrice := hHeadData.2
      let base : (G.coverSplit).Walk ((G.coverSplit).tail e) ((G.coverSplit).head e) := .cons e (.nil _)
      have hBase : multisetCost (coverSplitCost c) base.counts = coverSplitCost c e :=
        singleton_walk_cost G.coverSplit _ e
      have hAdj : adj (.inl q) = coverSplitCost c e +
          (if a then tailPrice e else 0) + potential (R.tail (.inl q)) := by
        unfold adj
        rw [hHeadPrice]
        change coverSplitCost c e + (if a then tailPrice e else 0) + (if b then headPrice e else 0) +
          potential (R.tail (.inl q)) - (if b then headPrice e else 0) = _
        ring
      cases a
      · obtain ⟨Q, hc, ha⟩ := transport base (u' := port (R.tail (.inl q))) rfl hHeadEq.symm (bound := adj (.inl q)) (by
          rw [hBase, hAdj]
          simp [potential, R, q, coverRerouted, reroutedEndpoint])
        exact ⟨Q, hc, ha.trans rfl⟩
      · cases hw : owner ((G.coverSplit).tail e) with
        | none => simpa [q, hw] using hTail q he rfl
        | some ib =>
          obtain ⟨i, a⟩ := ib
          have hn : R.tail (.inl q) = .inr (i, a) := by
            simp [R, q, coverRerouted, reroutedEndpoint, hw]
          have hq := hExit i a q he hn
          have hEq : e = (exit i).1 := congrArg Prod.fst hq
          have hStart : ((((G.coverSplit).head (entry i).1).1, a) : V × Bool) = port (R.tail (.inl q)) := by
            rw [hn]
            rfl
          have hMid : ((((G.coverSplit).tail (exit i).1).1, a) : V × Bool) = (G.coverSplit).tail e :=
            Prod.ext (congrArg (fun e : L => ((G.coverSplit).tail e).1) hEq.symm) (hOwner _ i a hw).symm
          let path := G.liftCoverWalk a (repair i)
          let inside : (G.coverSplit).Walk (((G.coverSplit).head (entry i).1).1, a) ((G.coverSplit).tail e) := hMid ▸ path
          have hInside : multisetCost (coverSplitCost c) inside.counts =
              multisetCost c (repair i).counts := by
            have eq {u v v' : V × Bool} (P : (G.coverSplit).Walk u v) (hv : v = v') :
                multisetCost (coverSplitCost c) (hv ▸ P : (G.coverSplit).Walk u v').counts =
                  multisetCost (coverSplitCost c) P.counts := by subst v'; rfl
            exact (eq path hMid).trans (G.liftCoverWalk_cost c a (repair i))
          have hPrice : multisetCost (coverSplitCost c) (inside.append base).counts ≤ adj (.inl q) := by
            rw [Walk.counts_append, multisetCost_add, hInside, hBase, hAdj, hn]
            have hr := hRepair i
            rw [congrArg tailPrice hEq.symm] at hr
            change _ ≤ coverSplitCost c e + tailPrice e + headPrice (entry i).1
            linarith
          obtain ⟨Q, hCost, hArcs⟩ := transport (inside.append base) hStart hHeadEq.symm hPrice
          refine ⟨Q, hCost, hArcs.trans ?_⟩
          have hInsideArcs : inside.arcs = path.arcs := by
            have eq {u v v' : V × Bool} (P : (G.coverSplit).Walk u v) (hv : v = v') :
                (hv ▸ P : (G.coverSplit).Walk u v').arcs = P.arcs := by subst v'; rfl
            exact eq path hMid
          rw [Walk.arcs_append, hInsideArcs, G.liftCoverWalk_arcs]
          simp [coverRepairLabels, reroutedEndpoint, hw, base, Walk.arcs]
    · let e : L := .inr (((G.coverSplit).head (entry i).1).1, true)
      let Q : (G.coverSplit).Walk (port (R.tail (.inr i))) (port (R.head (.inr i))) := .cons e (.nil _)
      refine ⟨Q, ?_, rfl⟩
      change multisetCost (coverSplitCost c)
        (Walk.cons e (Walk.nil (G.coverSplit.head e))).counts ≤ _
      rw [singleton_walk_cost]
      change (0 : ℝ) ≤ 0 + headPrice (entry i).1 - headPrice (entry i).1
      linarith
  choose route hroute hLabels using chooseRoute
  obtain ⟨before, hBefore⟩ := R.integral_circuit_decomposition Y hY
  have hne (e : E) (he : 0 < Y e) : (route e he).arcs ≠ [] := by
    rw [hLabels e he]
    rcases e with ⟨e, t, b⟩ | i <;> simp [coverRepairLabels]
  obtain ⟨after, hAfter, hCounts, hCost⟩ := (G.coverSplit).restoreCoverCircuits_cost R port Y route hne before hBefore
    (coverSplitCost c) adj hroute
  refine ⟨before, after, hBefore, hAfter.imp (fun _ _ h => ⟨h.1, h.2.1⟩), ?_, hAfter.imp (fun _ _ h => h.2.2.2), ?_, ?_⟩
  · apply hAfter.imp
    intro P Q h
    rw [h.2.2.1]
    apply congrArg (fun f => P.2.arcs.flatMap f)
    funext e
    by_cases hp : 0 < Y e
    · simp only [dif_pos hp, if_pos hp, hLabels]
    · simp only [dif_neg hp, if_neg hp]
  · clear hAfter hCounts hCost
    induction after with
    | nil => simp [Balanced, indegree, outdegree]
    | cons P Cs ih =>
      change (G.coverSplit).Balanced (P.counts + (Cs.map Circuit.counts).sum)
      apply (G.coverSplit).balanced_add _ ih
      intro v
      have h := P.2.degree_identity v
      change G.coverSplit.indegree P.2.counts v = G.coverSplit.outdegree P.2.counts v
      omega
  · have eq := R.circulation_potential_cost price potential Y hY
    exact hCost.trans_eq eq

end Restore
end ATSP.Network
