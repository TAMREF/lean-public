import ATSP.PrivateExterior
import ATSP.Passages
import ATSP.VirtualBackbone

open Classical

namespace ATSP.Network

variable {U O E V A J : Type} {G : Network O E} {K : Network V A}

section Ports

variable (source target : A → U) (entry exit : J → U)

def pairedSource : A ⊕ (J × Bool) → U
  | .inl a => source a
  | .inr (j, false) => exit j
  | .inr (j, true) => entry j

def pairedTarget : A ⊕ (J × Bool) → U
  | .inl a => target a
  | .inr (j, _) => entry j

variable (val : U → O)
variable (edge : ∀ a, G.Walk (val (source a)) (val (target a)))
variable (returnPath : ∀ j, G.Walk (val (exit j)) (val (entry j)))

def pairedEdge : ∀ a, G.Walk (val (pairedSource source entry exit a)) (val (pairedTarget target entry a))
  | .inl a => edge a
  | .inr (j, false) => returnPath j
  | .inr (j, true) => .nil (val (entry j))

variable (π : U → V)
variable (hsource : ∀ a, π (source a) = K.tail a)
variable (htarget : ∀ a, π (target a) = K.head a)

local notation "N" => K.pairedExterior (π ∘ entry) (π ∘ exit) (id : J → J)

include hsource in
theorem pairedSource_fiber (a : A ⊕ (J × Bool)) (q : V)
    (h : (N).tail a = .inl q) : π (pairedSource source entry exit a) = q := by
  rcases a with a | ⟨j, b⟩
  · exact (hsource a).trans (Sum.inl.inj h)
  · cases b
    · exact Sum.inl.inj h
    · cases h

include htarget in
theorem pairedTarget_fiber (a : A ⊕ (J × Bool)) (q : V)
    (h : (N).head a = .inl q) : π (pairedTarget target entry a) = q := by
  rcases a with a | ⟨j, b⟩
  · exact (htarget a).trans (Sum.inl.inj h)
  · cases b
    · cases h
    · exact Sum.inl.inj h

private theorem private_ports_equal (a b : A ⊕ (J × Bool)) (j : J)
    (ha : (N).head a = .inr j) (hb : (N).tail b = .inr j) :
    pairedTarget target entry a = pairedSource source entry exit b := by
  rcases a with a | ⟨k, c⟩
  · cases ha
  rcases b with b | ⟨l, d⟩
  · cases hb
  cases c <;> cases d <;> simp_all [pairedExterior, pairedSource, pairedTarget]

include hsource htarget in
private theorem paired_ports_agree (a b : A ⊕ (J × Bool)) (h : (N).head a = (N).tail b) :
    π (pairedTarget target entry a) = π (pairedSource source entry exit b) := by
  cases he : (N).head a with
  | inl q =>
    exact (pairedTarget_fiber target entry exit π htarget a q he).trans
      (pairedSource_fiber source entry exit π hsource b q (h.symm.trans he)).symm
  | inr j => exact congrArg π (private_ports_equal source target entry exit π a b j he (h.symm.trans he))

variable (route : ∀ u v, π u = π v → G.Walk (val u) (val v))

noncomputable def pairedRoute (a b : A ⊕ (J × Bool)) (h : (N).head a = (N).tail b) :
    G.Walk (val (pairedTarget target entry a)) (val (pairedSource source entry exit b)) :=
  match he : (N).head a with
  | .inl _ => route _ _ (paired_ports_agree source target entry exit π hsource htarget a b h)
  | .inr j =>
    let hport := private_ports_equal source target entry exit π a b j he (h.symm.trans he)
    hport ▸ .nil (val (pairedTarget target entry a))

/-- Restore a quotient circuit with private exterior arcs. Each private
arrival realizes the prescribed full return; the matching departure and the
route at the private vertex add no edges. At real vertices we use the
canonical route between the two original ports. -/
theorem restore_paired_circuit [Fintype E] (c : E → ℝ)
    (C : (N).Circuit) (hne : C.2.arcs ≠ []) :
    ∃ R : G.Circuit,
      multisetCost c R.counts =
        (C.2.arcs.map (fun a => multisetCost c
          (pairedEdge source target entry exit val edge returnPath a).counts)).sum +
        (C.passages.map (fun p => ((passageRouteArcs
          (val ∘ pairedSource source entry exit) (val ∘ pairedTarget target entry)
          (pairedRoute source target entry exit val π hsource htarget route) p).map c).sum)).sum ∧
      (∀ a ∈ C.2.arcs, (pairedEdge source target entry exit val edge returnPath a).vertices ⊆ R.2.vertices) ∧
      (∀ p ∈ C.passages, ∀ h : (N).head p.1 = (N).tail p.2,
        (pairedRoute source target entry exit val π hsource htarget route p.1 p.2 h).vertices ⊆ R.2.vertices) ∧
      (∀ q, Sum.inl q ∈ C.2.vertices → ∃ u, val u ∈ R.2.vertices ∧ π u = q) ∧
      R.2.arcs.Perm (C.2.arcs.flatMap (fun a => (pairedEdge source target entry exit val edge returnPath a).arcs) ++
        C.passages.flatMap (passageRouteArcs (val ∘ pairedSource source entry exit)
          (val ∘ pairedTarget target entry) (pairedRoute source target entry exit val π hsource htarget route))) := by
  obtain ⟨R, hcost, hE, hP, hperm⟩ := restore_circuit_cost
    (val ∘ pairedSource source entry exit) (val ∘ pairedTarget target entry)
    (pairedEdge source target entry exit val edge returnPath)
    (pairedRoute source target entry exit val π hsource htarget route) c C hne
  refine ⟨R, hcost, hE, hP, ?_, hperm⟩
  intro q hq
  obtain ⟨p, hp, he⟩ := C.passage_exists hne hq
  have hArc : p.1 ∈ C.2.arcs := by
    rw [← C.passages_in]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  exact ⟨pairedTarget target entry p.1, hE p.1 hArc
    (pairedEdge source target entry exit val edge returnPath p.1).end_mem,
    pairedTarget_fiber target entry exit π htarget p.1 q he⟩

/-- A retained private return has a real backbone visit in the same
projected circuit. -/
theorem paired_split_real_attachment [Fintype A] [Fintype J] [Fintype V]
    (x : A ⊕ (J × Bool) → ℚ) (rank : V → ℕ) (Qback : Set V)
    (C : (N).coverSplit.Circuit)
    (hAllowed : ∀ e ∈ C.2.arcs, (N).CoverSplitAllowed x (pairedExteriorRank rank)
      ((Sum.inl '' Qback) ∪ Set.range Sum.inr) e)
    {j : J} {b layer : Bool} (hprivate : Sum.inl (Sum.inr (j, b), layer) ∈ C.2.arcs) :
    ∃ q ∈ Qback, Sum.inl q ∈ (C.projectCover (N)).2.vertices := by
  have hin (a : A ⊕ (J × Bool)) (_ : 0 < x a)
      (ha : (N).head a ∈ Set.range Sum.inr) :
      pairedExteriorRank rank ((N).head a) < pairedExteriorRank rank ((N).tail a) := by
    rcases a with a | ⟨j, b⟩
    · obtain ⟨p, hp⟩ := ha
      cases hp
    · cases b
      · exact Nat.zero_lt_succ _
      · obtain ⟨p, hp⟩ := ha
        cases hp
  have hout (a : A ⊕ (J × Bool)) (_ : 0 < x a)
      (ha : (N).tail a ∈ Set.range Sum.inr) :
      pairedExteriorRank rank ((N).tail a) < pairedExteriorRank rank ((N).head a) := by
    rcases a with a | ⟨j, b⟩
    · obtain ⟨p, hp⟩ := ha
      cases hp
    · cases b
      · obtain ⟨p, hp⟩ := ha
        cases hp
      · exact Nat.zero_lt_succ _
  have hincident : (N).tail (.inr (j, b)) ∈ Set.range Sum.inr ∨
      (N).head (.inr (j, b)) ∈ Set.range Sum.inr := by
    cases b
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
  obtain ⟨q, ⟨hq | hq, hnp⟩, hqQ⟩ :=
    (N).private_cover_circuit_attaches Set.subset_union_right hin hout C hAllowed hprivate hincident
  · obtain ⟨v, hv, rfl⟩ := hq
    exact ⟨v, hv, hqQ⟩
  · exact (hnp hq).elim

/-- A retained split circuit that uses a private exterior arc lifts to an
actual closed walk meeting the inherited backbone. Its cost is accounted
for by the original labelled arcs, the fixed returns and the real port
passages of the projected circuit. -/
theorem restore_paired_split_circuit [Fintype E] [Fintype A] [Fintype J] [Fintype V]
    (c : E → ℝ) (x : A ⊕ (J × Bool) → ℚ) (rank : V → ℕ)
    (Qback : Set V) (B : Set O) (hB : ∀ u, π u ∈ Qback → val u ∈ B)
    (C : (N).coverSplit.Circuit)
    (hAllowed : ∀ e ∈ C.2.arcs, (N).CoverSplitAllowed x (pairedExteriorRank rank)
      ((Sum.inl '' Qback) ∪ Set.range Sum.inr) e)
    {j : J} {b layer : Bool} (hprivate : Sum.inl (Sum.inr (j, b), layer) ∈ C.2.arcs) :
    let projected := C.projectCover (N)
    ∃ R : G.Circuit,
      multisetCost c R.counts =
        (projected.2.arcs.map (fun a => multisetCost c
          (pairedEdge source target entry exit val edge returnPath a).counts)).sum +
        (projected.passages.map (fun p => ((passageRouteArcs
          (val ∘ pairedSource source entry exit) (val ∘ pairedTarget target entry)
          (pairedRoute source target entry exit val π hsource htarget route) p).map c).sum)).sum ∧
      (∀ a ∈ projected.2.arcs, (pairedEdge source target entry exit val edge returnPath a).vertices ⊆ R.2.vertices) ∧
      (∀ p ∈ projected.passages, ∀ h : (N).head p.1 = (N).tail p.2,
        (pairedRoute source target entry exit val π hsource htarget route p.1 p.2 h).vertices ⊆ R.2.vertices) ∧
      (R.2.vertices ∩ B).Nonempty := by
  let Q := C.projectCover (N)
  have hArc : Sum.inr (j, b) ∈ Q.2.arcs := by
    change _ ∈ (C.2.projectCover (N)).arcs
    rw [Walk.projectCover_arcs]
    exact List.mem_filterMap.mpr ⟨_, hprivate, rfl⟩
  have hne : Q.2.arcs ≠ [] := fun h => by rw [h] at hArc; cases hArc
  obtain ⟨R, hcost, hE, hP, hQ, _⟩ :=
    restore_paired_circuit source target entry exit val edge returnPath π hsource htarget route c Q hne
  obtain ⟨v, hv, hqQ⟩ := paired_split_real_attachment (K := K) entry exit π x rank Qback C hAllowed hprivate
  obtain ⟨u, hu, he⟩ := hQ v hqQ
  exact ⟨R, hcost, hE, hP, val u, hu, hB u (he ▸ hv)⟩


/-- Consume the retained terminal list from merging. After discarding the
virtual arc labels, a circuit using a private return becomes an actual
closed walk through the inherited backbone. The exact price identity is
kept on that same walk. -/
theorem restore_retained_private_circuit [Fintype E] [Fintype A] [Fintype J] [Fintype V]
    (c : E → ℝ) (x : A ⊕ (J × Bool) → ℚ) (rank : V → ℕ)
    (Qback : Set V) (B : Set O) (hB : ∀ u, π u ∈ Qback → val u ∈ B)
    (root : V ⊕ J) (hroot : root ∈ ((Sum.inl '' Qback) ∪ Set.range Sum.inr : Set (V ⊕ J)))
    (back : List ((N).withVirtualBackbone ((Sum.inl '' Qback) ∪ Set.range Sum.inr) root).coverSplit.Circuit)
    (hallowed : ∀ e, 0 < (back.map Circuit.counts).sum e →
      ((N).withVirtualBackbone ((Sum.inl '' Qback) ∪ Set.range Sum.inr) root).CoverSplitAllowed
        (Sum.elim x (fun _ => 0)) (pairedExteriorRank rank)
        ((Sum.inl '' Qback) ∪ Set.range Sum.inr) e)
    (C : ((N).withVirtualBackbone ((Sum.inl '' Qback) ∪ Set.range Sum.inr) root).coverSplit.Circuit)
    (hC : C ∈ back) {j : J} {b layer : Bool}
    (hprivate : Sum.inl (Sum.inl (Sum.inr (j, b)), layer) ∈ C.2.arcs) :
    ∃ (Q : (N).coverSplit.Circuit) (R : G.Circuit),
      Q.2.arcs.map (fun e => e.elim (fun ab => Sum.inl (Sum.inl ab.1, ab.2)) Sum.inr) = C.2.arcs ∧
      (R.2.vertices ∩ B).Nonempty ∧
      let projected := Q.projectCover (N)
      multisetCost c R.counts =
        (projected.2.arcs.map (fun a => multisetCost c
          (pairedEdge source target entry exit val edge returnPath a).counts)).sum +
        (projected.passages.map (fun p => ((passageRouteArcs
          (val ∘ pairedSource source entry exit) (val ∘ pairedTarget target entry)
          (pairedRoute source target entry exit val π hsource htarget route) p).map c).sum)).sum := by
  let B₀ : Set (V ⊕ J) := (Sum.inl '' Qback) ∪ Set.range Sum.inr
  obtain ⟨Q, hQ, -, hsupport⟩ := (N).restore_virtual_split_circuit B₀ root hroot x
    (pairedExteriorRank rank) C (fun e he => by
      rw [(N).virtualBackbone_vertices B₀ root hroot]
      exact hallowed e (((C.2.counts_pos e).mpr he).trans_le (circuit_count_le hC e)))
  have hprivate' : Sum.inl (Sum.inr (j, b), layer) ∈ Q.2.arcs := by
    rw [← hQ] at hprivate
    obtain ⟨e, he, h⟩ := List.mem_map.mp hprivate
    rcases e with ⟨a, d⟩ | s
    · cases h
      exact he
    · cases h
  obtain ⟨R, hcost, -, -, hr⟩ := restore_paired_split_circuit source target entry exit val edge returnPath
    π hsource htarget route c x rank Qback B hB Q hsupport hprivate'
  exact ⟨Q, R, hQ, hr, hcost⟩


end Ports

end ATSP.Network
