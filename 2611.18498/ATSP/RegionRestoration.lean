import ATSP.RegionMerge
import ATSP.PrivateRestoration

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

noncomputable section

local instance {U : Type} [Fintype U] (s : Set U) : Fintype ↥s := Fintype.ofFinite _

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
variable (W : Finset V) (B : G.Backbone)

local notation "kids" => children D.family W (B.vertexFinset G)
local notation "Qv" => MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar
local notation "π" => missedPort D.family W (Backbone.vertexFinset G B) D.laminar
local notation "Kq" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "E" => G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar
local notation "U" => {v // v ∈ W}

private theorem child_fiber (L : ↥(kids)) (q : Qv)
    (hq : missedImage D.family W (B.vertexFinset G) D.laminar L.1 = {q}) (u : U) :
    u.1 ∈ L.1 ↔ (π) u = q := by
  have hs : L.1 ∈ survivingDescendants D.family W (B.vertexFinset G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(missed_child_data L.2).1, (missed_child_data L.2).2.1⟩, Or.inr L.2⟩
  have h := missedRealCut_mem (B := B.vertexFinset G) (hf := D.laminar)
    (S := missedImage D.family W (B.vertexFinset G) D.laminar L.1) u.2
  rw [survivingDescendant_cut D.laminar hs, hq] at h
  exact h

/-- A visit to a contracted vertex uses the canonical path, with the
original ports still present on the two incident labels. -/
def regionRoute (u v : U) (h : (π) u = (π) v) : G.Walk u.1 v.1 :=
  match hL : G.quotientChild D W B (.inl ((π) u) : Qv ⊕ Empty) with
  | some L =>
    let q := G.quotientChild_image D W B hL
    let he : (π) u = Classical.choose q := Sum.inl.inj (Classical.choose_spec q).1
    let hu := (G.child_fiber D W B L _ (Classical.choose_spec q).2 u).mpr he
    let hv := (G.child_fiber D W B L _ (Classical.choose_spec q).2 v).mpr (h.symm.trans he)
    P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩ ⟨u.1, hu⟩ ⟨v.1, hv⟩
  | none =>
    have he : u = v := by
      rcases missedPort_eq.mp h with he | ⟨L, hL', hu, -⟩
      · exact he
      obtain ⟨q, hq⟩ := missed_child_image_singleton D.laminar hL'
      have hq' : (π) u = q := (G.child_fiber D W B ⟨L, hL'⟩ q hq u).mp hu
      rw [hq', G.quotientChild_of_image D W B ⟨L, hL'⟩ q hq] at hL
      cases hL
    he ▸ .nil u.1

omit [Fintype V] [Fintype A] in
private theorem cast_nil_inside {u v : U} (h : u = v) :
    (show G.Walk u.1 v.1 from h ▸ .nil u.1).vertices ⊆ (↑W : Set V) := by
  cases h
  exact Set.singleton_subset_iff.mpr u.2

theorem regionRoute_inside (u v : U) (h : (π) u = (π) v) :
    (G.regionRoute D P W B u v h).vertices ⊆ (↑W : Set V) := by
  unfold regionRoute
  split
  next L hL => exact (P.inside ..).trans (missed_child_data L.2).2.1.le
  next => exact G.cast_nil_inside W _

theorem regionRoute_child (L : ↥(kids)) (q : Qv)
    (hq : missedImage D.family W (B.vertexFinset G) D.laminar L.1 = {q})
    (u v : U) (hu : (π) u = q) (hv : (π) v = q) :
    G.regionRoute D P W B u v (hu.trans hv.symm) =
      P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩
        ⟨u.1, (G.child_fiber D W B L q hq u).mpr hu⟩
        ⟨v.1, (G.child_fiber D W B L q hq v).mpr hv⟩ := by
  have he := G.quotientChild_of_image (J := Empty) D W B L q hq
  unfold regionRoute
  split
  next M hM =>
    rw [hu, he] at hM
    obtain rfl := Option.some.inj hM
    rfl
  next hM =>
    rw [hu, he] at hM
    cases hM

variable {J : Type} [Fintype J] (entry exit : J → {v // v ∈ W})

local notation "N" => pairedExterior (Kq) ((π) ∘ entry) ((π) ∘ exit) (id : J → J)
local notation "Pa" => (G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar ⊕ (J × Bool))

def quotientSource (e : E) : U := ⟨G.tail e.1, Classical.choose e.2⟩

def quotientTarget (e : E) : U :=
  ⟨G.head e.1, Classical.choose (Classical.choose_spec e.2)⟩

variable (hW : W ∈ D.family ∨ W = Finset.univ)

def regionEdge (e : Pa) : G.Walk
    (pairedSource (G.quotientSource D W B) entry exit e).1
    (pairedTarget (G.quotientTarget D W B) entry e).1 :=
  pairedEdge (G.quotientSource D W B) (G.quotientTarget D W B) entry exit Subtype.val
    (fun e => .cons e.1 (.nil _)) (fun j => P.path ⟨W, hW⟩ (exit j) (entry j)) e

def regionPassage (e f : Pa) (h : (N).head e = (N).tail f) :
    G.Walk (pairedTarget (G.quotientTarget D W B) entry e).1
      (pairedSource (G.quotientSource D W B) entry exit f).1 :=
  pairedRoute (K := (Kq)) (G.quotientSource D W B) (G.quotientTarget D W B)
    entry exit Subtype.val (π) (fun _ => rfl) (fun _ => rfl) (G.regionRoute D P W B) e f h

omit [Fintype J] in
theorem regionEdge_inside (e : Pa) : (G.regionEdge D P W B entry exit hW e).vertices ⊆ (↑W : Set V) := by
  rcases e with e | ⟨j, b⟩
  · intro v hv
    rcases hv with h | h
    · exact h ▸ (G.quotientSource D W B e).2
    · have he : v = G.head e.1 := h
      exact he ▸ (G.quotientTarget D W B e).2
  · cases b
    · exact P.inside ⟨W, hW⟩ (exit j) (entry j)
    · exact Set.singleton_subset_iff.mpr (entry j).2

omit [Fintype J] in
theorem regionPassage_inside (e f : Pa) (h : (N).head e = (N).tail f) :
    (G.regionPassage D P W B entry exit e f h).vertices ⊆ (↑W : Set V) := by
  unfold regionPassage pairedRoute
  split
  · exact G.regionRoute_inside D P W B _ _ _
  · exact G.cast_nil_inside W _

omit [Fintype J] in
theorem regionPassage_child (L : ↥(kids)) (q : Qv)
    (hq : missedImage D.family W (B.vertexFinset G) D.laminar L.1 = {q})
    (e f : Pa) (he : (N).head e = .inl q) (hf : (N).tail f = .inl q) :
    ∃ (hu : (pairedTarget (G.quotientTarget D W B) entry e).1 ∈ L.1)
      (hv : (pairedSource (G.quotientSource D W B) entry exit f).1 ∈ L.1),
      G.regionPassage D P W B entry exit e f (he.trans hf.symm) =
        P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩
          ⟨(pairedTarget (G.quotientTarget D W B) entry e).1, hu⟩
          ⟨(pairedSource (G.quotientSource D W B) entry exit f).1, hv⟩ := by
  have hu := pairedTarget_fiber (K := (Kq)) (G.quotientTarget D W B) entry exit (π) (fun _ => rfl) e q he
  have hv := pairedSource_fiber (K := (Kq)) (G.quotientSource D W B) entry exit (π) (fun _ => rfl) f q hf
  refine ⟨(G.child_fiber D W B L q hq _).mpr hu, (G.child_fiber D W B L q hq _).mpr hv, ?_⟩
  unfold regionPassage pairedRoute
  split
  · exact G.regionRoute_child D P W B L q hq _ _ hu hv
  · rename_i hn
    rw [he] at hn
    cases hn

omit [Fintype J] in
theorem regionPassage_uncharged (e f : Pa) (h : (N).head e = (N).tail f)
    (hn : G.quotientChild D W B ((N).head e) = none) :
    (G.regionPassage D P W B entry exit e f h).arcs = [] := by
  have nilArcs {u v : U} (he : u = v) : (show G.Walk u.1 v.1 from he ▸ .nil u.1).arcs = [] := by
    cases he
    rfl
  unfold regionPassage pairedRoute
  split
  next q he =>
    have hu := pairedTarget_fiber (K := (Kq)) (G.quotientTarget D W B) entry exit (π) (fun _ => rfl) e q he
    have hn' : G.quotientChild D W B (.inl q : Qv ⊕ Empty) = none := by
      cases hh : G.quotientChild D W B (.inl q : Qv ⊕ Empty) with
      | none => rfl
      | some L =>
        obtain ⟨z, hz, hL⟩ := G.quotientChild_image D W B hh
        obtain rfl := Sum.inl.inj hz
        rw [he, G.quotientChild_of_image D W B L q hL] at hn
        cases hn
    unfold regionRoute
    split
    next L hL =>
      rw [hu, hn'] at hL
      cases hL
    next => exact nilArcs _
  next => exact nilArcs _

def passageArcCost (p : Pa × Pa) : ℝ :=
  ((passageRouteArcs
    (Subtype.val ∘ pairedSource (G.quotientSource D W B) entry exit)
    (Subtype.val ∘ pairedTarget (G.quotientTarget D W B) entry)
    (G.regionPassage D P W B entry exit) p).map (D.arcCost G)).sum

/-- The restoration of a particular quotient circuit, with the charged
passages and each realised arc still tied to that circuit. -/
structure RegionCircuitLift (C : (N).Circuit) where
  circuit : G.Circuit
  inside : G.inside circuit.counts (↑W : Set V)
  cost : multisetCost (D.arcCost G) circuit.counts =
    (C.2.arcs.map (fun e => multisetCost (D.arcCost G) (G.regionEdge D P W B entry exit hW e).counts)).sum +
    (C.passages.map (G.passageArcCost D P W B entry exit)).sum
  edge : ∀ e ∈ C.2.arcs, (G.regionEdge D P W B entry exit hW e).vertices ⊆ circuit.2.vertices
  passage : ∀ p ∈ C.passages, ∀ h : (N).head p.1 = (N).tail p.2,
    (G.regionPassage D P W B entry exit p.1 p.2 h).vertices ⊆ circuit.2.vertices
  real : ∀ q, Sum.inl q ∈ C.2.vertices → ∃ u : U, u.1 ∈ circuit.2.vertices ∧ (π) u = q

omit [Fintype J] in
/-- Restore a circuit to original arcs and canonical paths, preserving its
original ports and every internal path in the same actual closed walk. -/
theorem restore_region_circuit (r : U) (C : (N).Circuit) :
    Nonempty (G.RegionCircuitLift D P W B entry exit hW C) := by
  by_cases hne : C.2.arcs = []
  · have hpas : C.passages = [] := by simp [Circuit.passages, hne]
    let u : U := match C.1 with
      | .inl q => Classical.choose (show ∃ w : U, (π) w = q from Quotient.exists_rep q)
      | .inr _ => r
    let R : G.Circuit := ⟨u.1, .nil u.1⟩
    have hz : R.counts = 0 := by funext e; simp [R, Circuit.counts, Walk.counts, Walk.arcs]
    refine ⟨⟨R, by simp [hz, inside], by simp [hz, hne, hpas, multisetCost, cost],
      by simp [hne], by simp [hpas], ?_⟩⟩
    intro q hq
    have he : Sum.inl q = C.1 := by
      have hsub := C.2.vertices_subset (W := ({C.1} : Set (Qv ⊕ J)))
        (Set.mem_singleton _) (fun a ha => by simp [hne] at ha)
      exact hsub hq
    refine ⟨u, R.2.start_mem, ?_⟩
    have hu : u = Classical.choose (show ∃ w : U, (π) w = q from Quotient.exists_rep q) := by
      simp [u, ← he]
    rw [hu]
    exact Classical.choose_spec (p := fun w : U => (π) w = q) _
  obtain ⟨R, hc, hE, hP, hQ, hperm⟩ := restore_paired_circuit (K := (Kq))
    (G.quotientSource D W B) (G.quotientTarget D W B) entry exit Subtype.val
    (fun e => .cons e.1 (.nil _)) (fun j => P.path ⟨W, hW⟩ (exit j) (entry j))
    (π) (fun _ => rfl) (fun _ => rfl) (G.regionRoute D P W B) (D.arcCost G) C hne
  refine ⟨⟨R, ?_, hc, hE, hP, hQ⟩⟩
  intro e he
  have hm := (hperm.mem_iff).mp ((R.2.counts_pos e).mp he)
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
    have hi := G.regionEdge_inside D P W B entry exit hW a
    have ht := (G.regionEdge D P W B entry exit hW a).endpoints_mem ha
    exact ⟨hi ht.1, hi ht.2⟩
  · obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp hm
    have hadj := C.passages_adjacent p hp
    rw [passageRouteArcs, dif_pos hadj] at ha
    have hi := G.regionPassage_inside D P W B entry exit _ _ hadj
    have ht := (G.regionPassage D P W B entry exit _ _ hadj).endpoints_mem ha
    exact ⟨hi ht.1, hi ht.2⟩

variable (r : {v // v ∈ W}) (hr : r.1 ∈ B.vertices)

local notation "B₀" => privateBackboneVertices G (J := J) D W B

/-- Restore one of the local circuits retained by merging. -/
theorem restore_region_local (C : ((N).withVirtualBackbone (B₀) (.inl ((π) r))).Circuit)
    (hlocal : ∀ v ∈ C.2.vertices, v ∉
      ((N).virtualBackbone (B₀) (.inl ((π) r)) (G.privateBackbone_root D W B r hr)).vertices) :
    ∃ Q : (N).Circuit, Q.2.arcs.map Sum.inl = C.2.arcs ∧ Q.2.vertices = C.2.vertices ∧
      Nonempty (G.RegionCircuitLift D P W B entry exit hW Q) := by
  obtain ⟨Q, ha, hv⟩ := (N).restore_virtual_local_circuit (B₀) (.inl ((π) r))
    (G.privateBackbone_root D W B r hr) C hlocal
  exact ⟨Q, ha, hv, G.restore_region_circuit D P W B entry exit hW r Q⟩

/-- Restore a retained terminal split circuit. A circuit with a private
return is attached to the real inherited backbone on the same lift. -/
theorem restore_region_split (x : Pa → ℚ) (rank : Qv → ℕ)
    (C : ((N).withVirtualBackbone (B₀) (.inl ((π) r))).coverSplit.Circuit)
    (hAllowed : ∀ e ∈ C.2.arcs, ((N).withVirtualBackbone (B₀) (.inl ((π) r))).CoverSplitAllowed
      (Sum.elim x (fun _ => 0)) (pairedExteriorRank rank)
      ((N).virtualBackbone (B₀) (.inl ((π) r)) (G.privateBackbone_root D W B r hr)).vertices e) :
    ∃ S : (N).coverSplit.Circuit,
      S.2.arcs.map (fun e => e.elim (fun ab => Sum.inl (Sum.inl ab.1, ab.2)) Sum.inr) = C.2.arcs ∧
      ∃ R : G.RegionCircuitLift D P W B entry exit hW (S.projectCover (N)),
        ∀ j b, Sum.inr (j, b) ∈ (S.projectCover (N)).2.arcs →
          (R.circuit.2.vertices ∩ B.vertices).Nonempty := by
  obtain ⟨S, hS, -, ha⟩ := (N).restore_virtual_split_circuit (B₀) (.inl ((π) r))
    (G.privateBackbone_root D W B r hr) x (pairedExteriorRank rank) C hAllowed
  obtain ⟨R⟩ := G.restore_region_circuit D P W B entry exit hW r (S.projectCover (N))
  refine ⟨S, hS, R, ?_⟩
  intro j b h
  change _ ∈ (S.2.projectCover (N)).arcs at h
  rw [Walk.projectCover_arcs] at h
  obtain ⟨e, he, he'⟩ := List.mem_filterMap.mp h
  rcases e with ⟨a, layer⟩ | sw
  · have heq : a = Sum.inr (j, b) := Option.some.inj he'
    subst a
    let realBack := {q : Qv | ∃ u : {v // v ∈ W}, u.1 ∈ B.vertices ∧ (π) u = q}
    obtain ⟨q, hqB, hq⟩ := paired_split_real_attachment (K := (Kq)) entry exit (π)
      x rank realBack S ha he
    obtain ⟨u, hu, he⟩ := R.real q hq
    obtain ⟨v, hv, hvq⟩ := hqB
    have huv := missedPort_backbone_singleton (hvq.trans he.symm)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    exact ⟨u.1, hu, huv ▸ hv⟩
  · cases he'

local notation "Y" => withVirtualBackbone
  (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J))
  (privateBackboneVertices G (J := J) D W B)
  (Sum.inl (missedPort D.family W (Backbone.vertexFinset G B) D.laminar r))

structure RegionLocalLift (C : (Y).Circuit) where
  quotient : (N).Circuit
  lift : G.RegionCircuitLift D P W B entry exit hW quotient
  labels : quotient.2.arcs.map Sum.inl = C.2.arcs
  vertices : quotient.2.vertices = C.2.vertices

structure RegionTerminalLift (C : (Y).coverSplit.Circuit) where
  quotient : (N).Circuit
  lift : G.RegionCircuitLift D P W B entry exit hW quotient
  labels : quotient.2.arcs.map Sum.inl = (C.projectCover (Y)).2.arcs
  attachment : ∀ j b, Sum.inr (j, b) ∈ quotient.2.arcs →
    (lift.circuit.2.vertices ∩ B.vertices).Nonempty

local notation "virtual" => virtualBackbone
  (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J))
  (privateBackboneVertices G (J := J) D W B)
  (Sum.inl (missedPort D.family W (Backbone.vertexFinset G B) D.laminar r))
  (privateBackbone_root G D W B r hr)

/-- Consume the actual merge output. Each retained circuit is restored with
the same arc occurrences. The terminal circuits keep their split pairings. -/
theorem restore_region_merge (T : G.ChildTransports D P W B) (θ α comparison : ℝ)
    (data : (Y).MergeCoverInput (virtual))
    (out : G.RegionMerge D P W B entry exit (.inl ((π) r)) T θ
      (G.privateBackbone_root D W B r hr) data α comparison)
    (x : Pa → ℚ) (rank : Qv → ℕ)
    (hx : data.x = Sum.elim x (fun _ => 0)) (hrank : data.rank = pairedExteriorRank rank) :
    (∀ C ∈ out.localCircuits ++ out.terminalLocal, Nonempty (G.RegionLocalLift D P W B entry exit hW r C)) ∧
    (∀ C ∈ out.terminalSplit, Nonempty (G.RegionTerminalLift D P W B entry exit hW r C)) := by
  constructor
  · intro C hC
    obtain ⟨Q, ha, hv, ⟨R⟩⟩ := G.restore_region_local D P W B entry exit hW r hr C
      (out.localValid C hC).2.2.1
    exact ⟨⟨Q, R, ha, hv⟩⟩
  · intro C hC
    have hsupport e (he : e ∈ C.2.arcs) :
        (Y).CoverSplitAllowed (Sum.elim x (fun _ => 0)) (pairedExteriorRank rank) (virtual).vertices e := by
      rw [← hx, ← hrank]
      exact out.allowed e (((C.2.counts_pos e).mpr he).trans_le (circuit_count_le hC e))
    obtain ⟨S, hS, R, hB⟩ := G.restore_region_split D P W B entry exit hW r hr x rank C hsupport
    refine ⟨⟨S.projectCover (N), R, ?_, hB⟩⟩
    change (S.2.projectCover (N)).arcs.map Sum.inl = (C.2.projectCover (Y)).arcs
    rw [Walk.projectCover_arcs, Walk.projectCover_arcs, ← hS, List.map_filterMap, List.filterMap_map]
    congr 1
    funext e
    rcases e with ⟨a, b⟩ | s <;> rfl

end
end ATSP.Network
