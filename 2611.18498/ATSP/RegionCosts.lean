import ATSP.RegionRestoration

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)
variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
variable (W : Finset V) (B : G.Backbone)
variable {J : Type} (entry exit : J → {v // v ∈ W})

noncomputable section

local notation "kids" => children D.family W (B.vertexFinset G)
local notation "keep" => survivingDescendants D.family W (B.vertexFinset G)
local notation "Qv" => MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar
local notation "π" => missedPort D.family W (Backbone.vertexFinset G B) D.laminar
local notation "Kq" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "E" => G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar
local notation "N" => pairedExterior (Kq) ((π) ∘ entry) ((π) ∘ exit) (id : J → J)
local notation "Pa" => (G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar ⊕ (J × Bool))

def survivingShore (L : Finset V) : Set (Qv ⊕ J) :=
  Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L

def survivingCutCost (e : Pa) : ℝ :=
  ∑ L ∈ (keep), if (N).enters (G.survivingShore D W B L) e ∨
    (N).enters (G.survivingShore D W B L)ᶜ e then D.weight L else 0

theorem survivingShore_mem {L : Finset V} (hL : L ∈ (keep)) (u : {v // v ∈ W}) :
    Sum.inl ((π) u) ∈ (G.survivingShore D W B L : Set (Qv ⊕ J)) ↔ u.1 ∈ L := by
  have h := missedRealCut_mem (B := B.vertexFinset G) (hf := D.laminar)
    (S := missedImage D.family W (B.vertexFinset G) D.laminar L) u.2
  rw [survivingDescendant_cut D.laminar hL] at h
  simpa [survivingShore] using h.symm

theorem child_survives {L : Finset V} (hL : L ∈ (kids)) : L ∈ (keep) :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨(missed_child_data hL).1, (missed_child_data hL).2.1⟩, Or.inr hL⟩

def childEndpointCost (f g : Finset V → V → ℝ) (e : Pa) : ℝ :=
  ∑ L ∈ (kids),
    ((if (N).enters (G.survivingShore D W B L) e then
      f L (pairedTarget (G.quotientTarget D W B) entry e).1 else 0) +
    (if (N).enters (G.survivingShore D W B L)ᶜ e then
      g L (pairedSource (G.quotientSource D W B) entry exit e).1 else 0))

/-- The adjustment on the labelled arcs uses the actual original ports. -/
theorem adjusted_eq (lam : ℝ) (τ d : Finset V → ℝ) (a b : Finset V → V → ℝ)
    (exterior : J → ℝ) (e : Pa) :
    G.privateAdjustedObjective D W B entry exit lam τ d a b exterior e =
      G.survivingCutCost D W B entry exit e +
      G.childEndpointCost D W B entry exit
        (fun L u => τ L * d L / 2 - lam * a L u) (fun L v => τ L * d L / 2 - lam * b L v) e +
      (match e with | .inr (j, false) => exterior j | _ => 0) := by
  unfold privateAdjustedObjective survivingCutCost childEndpointCost survivingShore
  dsimp only
  congr 2 <;> try rfl
  · apply Finset.sum_congr rfl
    intro L _
    rcases e with e | ⟨j, b'⟩
    · rfl
    · cases b' <;> simp [privateHeadPrice, privateTailPrice, pairedExterior, enters,
        pairedSource, pairedTarget]
  · rcases e with e | ⟨j, b'⟩
    · rfl
    · cases b' <;> rfl

/-- The surviving cuts and the original child endpoint costs partition the
true cost of a real arc of the quotient. -/
theorem real_edge_price (hW : W ∈ D.family ∨ W = Finset.univ) (e : E) :
    D.arcCost G e.1 =
      G.survivingCutCost D W B entry exit (.inl e) +
      G.childEndpointCost D W B entry exit (fun L u => D.endpointWeight G L u)
        (fun L u => D.endpointWeight G L u) (.inl e) := by
  let u := G.quotientSource D W B e
  let v := G.quotientTarget D W B e
  have hcross (L : Finset V) (hL : L ∈ (keep)) :
      ((N).enters (G.survivingShore D W B L) (.inl e) ↔ G.enters (↑L : Set V) e.1) ∧
      ((N).enters (G.survivingShore D W B L)ᶜ (.inl e) ↔ G.enters (↑L : Set V)ᶜ e.1) := by
    have hu := G.survivingShore_mem (J := J) D W B hL u
    have hv := G.survivingShore_mem (J := J) D W B hL v
    constructor
    · change ((Sum.inl ((π) u) : Qv ⊕ J) ∉ G.survivingShore D W B L ∧
          Sum.inl ((π) v) ∈ G.survivingShore D W B L) ↔ (u.1 ∉ L ∧ v.1 ∈ L)
      rw [hu, hv]
    · change (¬ (Sum.inl ((π) u) : Qv ⊕ J) ∉ G.survivingShore D W B L ∧
          Sum.inl ((π) v) ∉ G.survivingShore D W B L) ↔ (¬ u.1 ∉ L ∧ v.1 ∉ L)
      rw [hu, hv]
  rw [D.internal_arc_cost G hW e.1 u.2 v.2, G.surviving_sum D W B]
  unfold survivingCutCost childEndpointCost
  congr 1
  · apply Finset.sum_congr rfl
    intro L hL
    rw [(hcross L hL).1, (hcross L hL).2]
  · apply Finset.sum_congr rfl
    intro L hL
    rw [(hcross L (G.child_survives D W B hL)).1, (hcross L (G.child_survives D W B hL)).2]
    have hne : (π) u ≠ (π) v := Classical.choose_spec (Classical.choose_spec e.2)
    have hnot : ¬ (u.1 ∈ L ∧ v.1 ∈ L) :=
      fun h => hne (missedPort_eq.mpr (Or.inr ⟨L, hL, h.1, h.2⟩))
    change (∑ M ∈ descendants D.family L, if G.enters (↑M : Set V) e.1 ∨ G.enters (↑M : Set V)ᶜ e.1
      then D.weight M else 0) =
      (if G.enters (↑L : Set V) e.1 then D.endpointWeight G L v.1 else 0) +
      (if G.enters (↑L : Set V)ᶜ e.1 then D.endpointWeight G L u.1 else 0)
    by_cases hu : u.1 ∈ L <;> by_cases hv : v.1 ∈ L
    · exact (hnot ⟨hu, hv⟩).elim
    · have he : G.tail e.1 ∈ L := hu
      have hf : G.head e.1 ∉ L := hv
      simp only [enters, Finset.mem_coe, Set.mem_compl_iff, not_not, he, hf, not_true_eq_false,
        not_false_eq_true, and_true, false_and, if_false, if_true, zero_add]
      unfold StronglyLaminar.endpointWeight
      apply Finset.sum_congr rfl
      intro M hM
      have hn : G.head e.1 ∉ M := fun h => hv ((Finset.mem_filter.mp hM).2.le h)
      by_cases h : u.1 ∈ M
      · have h' : G.tail e.1 ∈ M := h
        simp [hn, h, h']
      · have h' : G.tail e.1 ∉ M := h
        simp [hn, h, h']
    · have he : G.tail e.1 ∉ L := hu
      have hf : G.head e.1 ∈ L := hv
      simp only [enters, Finset.mem_coe, Set.mem_compl_iff, not_not, he, hf, not_true_eq_false,
        not_false_eq_true, and_true, and_false, if_false, if_true, add_zero]
      unfold StronglyLaminar.endpointWeight
      apply Finset.sum_congr rfl
      intro M hM
      have hn : G.tail e.1 ∉ M := fun h => hu ((Finset.mem_filter.mp hM).2.le h)
      by_cases h : v.1 ∈ M
      · have h' : G.head e.1 ∈ M := h
        simp [hn, h, h']
      · have h' : G.head e.1 ∉ M := h
        simp [hn, h, h']
    · have he : G.tail e.1 ∉ L := hu
      have hf : G.head e.1 ∉ L := hv
      simp only [enters, Finset.mem_coe, Set.mem_compl_iff, not_not, he, hf, and_false,
        false_and, if_false, add_zero]
      apply Finset.sum_eq_zero
      intro M hM
      have ht : G.tail e.1 ∉ M := fun h => hu ((Finset.mem_filter.mp hM).2.le h)
      have hh : G.head e.1 ∉ M := fun h => hv ((Finset.mem_filter.mp hM).2.le h)
      simp [ht, hh]

theorem endpoint_partition (u : {v // v ∈ W}) :
    D.endpointWeight G W u.1 =
      (∑ L ∈ (keep), if u.1 ∈ L then D.weight L else 0) +
      ∑ L ∈ (kids), if u.1 ∈ L then D.endpointWeight G L u.1 else 0 := by
  unfold StronglyLaminar.endpointWeight
  rw [G.surviving_sum D W B]
  congr 1
  apply Finset.sum_congr rfl
  intro L hL
  by_cases hu : u.1 ∈ L
  · rw [if_pos hu]
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro M hM
    have hn : u.1 ∉ M := fun h => hu ((Finset.mem_filter.mp hM).2.le h)
    exact if_neg hn

variable (hW : W ∈ D.family ∨ W = Finset.univ)

def returnResidual (j : J) : ℝ :=
  multisetCost (D.arcCost G) (P.path ⟨W, hW⟩ (exit j) (entry j)).counts -
    (D.endpointWeight G W (exit j).1 + D.endpointWeight G W (entry j).1)

def returnPotential : Qv ⊕ J → ℝ
  | .inl _ => 0
  | .inr j => D.endpointWeight G W (entry j).1

/-- Every realised edge pays the surviving cuts and original endpoints.
The two labels for a private return share its residual via a potential
difference at the private vertex. -/
theorem region_edge_price (e : Pa) :
    multisetCost (D.arcCost G) (G.regionEdge D P W B entry exit hW e).counts =
      G.survivingCutCost D W B entry exit e +
      G.childEndpointCost D W B entry exit (fun L u => D.endpointWeight G L u)
        (fun L u => D.endpointWeight G L u) e +
      (match e with | .inr (j, false) => G.returnResidual D P W entry exit hW j | _ => 0) +
      (G.returnPotential D W B entry ((N).head e) - G.returnPotential D W B entry ((N).tail e)) := by
  rcases e with e | ⟨j, b⟩
  · have he : multisetCost (D.arcCost G) (G.regionEdge D P W B entry exit hW (.inl e)).counts =
        D.arcCost G e.1 := by
      rw [Walk.multisetCost_eq_arc_sum]
      simp [regionEdge, pairedEdge, Walk.arcs]
    rw [he]
    simpa [pairedExterior, returnPotential] using G.real_edge_price D W B entry exit hW e
  · cases b
    · have hpay :
          G.survivingCutCost D W B entry exit (.inr (j, false)) +
          G.childEndpointCost D W B entry exit (fun L u => D.endpointWeight G L u)
            (fun L u => D.endpointWeight G L u) (.inr (j, false)) =
          D.endpointWeight G W (exit j).1 := by
        rw [G.endpoint_partition D W B (exit j)]
        unfold survivingCutCost childEndpointCost
        congr 1
        · apply Finset.sum_congr rfl
          intro L hL
          have hs := G.survivingShore_mem (J := J) D W B hL (exit j)
          simp [pairedExterior, enters, show (Sum.inr j : Qv ⊕ J) ∉ G.survivingShore D W B L by
            simp [survivingShore], hs]
        · apply Finset.sum_congr rfl
          intro L hL
          have hs := G.survivingShore_mem (J := J) D W B (G.child_survives D W B hL) (exit j)
          simp [pairedExterior, enters, show (Sum.inr j : Qv ⊕ J) ∉ G.survivingShore D W B L by
            simp [survivingShore], hs, pairedSource]
      rw [hpay]
      change multisetCost (D.arcCost G) (P.path ⟨W, hW⟩ (exit j) (entry j)).counts = _
      simp only [returnResidual, returnPotential, pairedExterior, Function.comp_apply, id_eq, sub_zero]
      ring
    · have hpay :
          G.survivingCutCost D W B entry exit (.inr (j, true)) +
          G.childEndpointCost D W B entry exit (fun L u => D.endpointWeight G L u)
            (fun L u => D.endpointWeight G L u) (.inr (j, true)) =
          D.endpointWeight G W (entry j).1 := by
        rw [G.endpoint_partition D W B (entry j)]
        unfold survivingCutCost childEndpointCost
        congr 1
        · apply Finset.sum_congr rfl
          intro L hL
          have hs := G.survivingShore_mem (J := J) D W B hL (entry j)
          simp [pairedExterior, enters, show (Sum.inr j : Qv ⊕ J) ∉ G.survivingShore D W B L by
            simp [survivingShore], hs]
        · apply Finset.sum_congr rfl
          intro L hL
          have hs := G.survivingShore_mem (J := J) D W B (G.child_survives D W B hL) (entry j)
          simp [pairedExterior, enters, show (Sum.inr j : Qv ⊕ J) ∉ G.survivingShore D W B L by
            simp [survivingShore], hs, pairedTarget]
      rw [hpay, Walk.multisetCost_eq_arc_sum]
      simp [regionEdge, pairedEdge, Walk.arcs, returnPotential, pairedExterior]

private theorem child_entry_iff (L : Finset V) (hL : L ∈ (kids)) (e : Pa) :
    (N).enters (G.survivingShore D W B L) e ↔ (N).head e ∈ G.survivingShore D W B L := by
  obtain ⟨q, hq⟩ := missed_child_image_singleton D.laminar hL
  have hs : G.survivingShore (J := J) D W B L = {Sum.inl q} := by simp [survivingShore, hq]
  rw [hs]
  constructor
  · exact And.right
  · intro h
    exact ⟨fun ht => G.paired_quotient_loopless D W (B.vertexFinset G) entry exit (id : J → J) e
      ((Set.mem_singleton_iff.mp ht).trans (Set.mem_singleton_iff.mp h).symm), h⟩

private theorem child_exit_iff (L : Finset V) (hL : L ∈ (kids)) (e : Pa) :
    (N).enters (G.survivingShore D W B L)ᶜ e ↔ (N).tail e ∈ G.survivingShore D W B L := by
  obtain ⟨q, hq⟩ := missed_child_image_singleton D.laminar hL
  have hs : G.survivingShore (J := J) D W B L = {Sum.inl q} := by simp [survivingShore, hq]
  rw [hs]
  constructor
  · exact fun h => not_not.mp h.1
  · intro h
    exact ⟨fun h' => h' h, fun hh =>
      G.paired_quotient_loopless D W (B.vertexFinset G) entry exit (id : J → J) e
        ((Set.mem_singleton_iff.mp h).trans (Set.mem_singleton_iff.mp hh).symm)⟩

private theorem Walk.sum_potential {Q F : Type} {K : Network Q F} {u v : Q}
    (P : K.Walk u v) (φ : Q → ℝ) :
    (P.arcs.map (fun e => φ (K.head e) - φ (K.tail e))).sum = φ v - φ u := by
  induction P with
  | nil => simp [Walk.arcs]
  | cons e P ih =>
    simp only [Walk.arcs, List.map_cons, List.sum_cons, ih]
    ring

private theorem Circuit.sum_outgoing_ports {Q F : Type} {K : Network Q F} (C : K.Circuit)
    (c : F → ℝ) : (C.passages.map (fun p => c p.2)).sum = (C.2.arcs.map c).sum := by
  have h := congrArg (fun l => (l.map c).sum) C.passages_out
  simp only [List.map_map, Function.comp_def] at h
  rw [h]
  cases he : C.2.arcs with
  | nil => rfl
  | cons a l => simp [add_comm]

def childPassageCharge (f g : Finset V → V → ℝ) (p : Pa × Pa) : ℝ :=
  G.passageArcCost D P W B entry exit p +
  ∑ L ∈ (kids), if (N).head p.1 ∈ G.survivingShore D W B L then
    f L (pairedTarget (G.quotientTarget D W B) entry p.1).1 +
    g L (pairedSource (G.quotientSource D W B) entry exit p.2).1 else 0

/-- Account for the restored circuit, using the actual incoming and
outgoing occurrence at each passage. The private potential telescopes. -/
theorem restored_circuit_price [Fintype J] (C : (N).Circuit)
    (R : G.RegionCircuitLift D P W B entry exit hW C) (base : Pa → ℝ)
    (f g : Finset V → V → ℝ) (φ : Qv ⊕ J → ℝ)
    (hEdge : ∀ e ∈ C.2.arcs,
      multisetCost (D.arcCost G) (G.regionEdge D P W B entry exit hW e).counts =
        base e + G.childEndpointCost D W B entry exit f g e + (φ ((N).head e) - φ ((N).tail e))) :
    multisetCost (D.arcCost G) R.circuit.counts =
      multisetCost base C.counts + (C.passages.map (G.childPassageCharge D P W B entry exit f g)).sum := by
  let inFee (e : Pa) := ∑ L ∈ (kids), if (N).head e ∈ G.survivingShore D W B L then
    f L (pairedTarget (G.quotientTarget D W B) entry e).1 else 0
  let outFee (e : Pa) := ∑ L ∈ (kids), if (N).tail e ∈ G.survivingShore D W B L then
    g L (pairedSource (G.quotientSource D W B) entry exit e).1 else 0
  have he (e : Pa) : G.childEndpointCost D W B entry exit f g e = inFee e + outFee e := by
    unfold childEndpointCost inFee outFee
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L hL
    rw [G.child_entry_iff D W B entry exit L hL, G.child_exit_iff D W B entry exit L hL]
  have hP (p : Pa × Pa) (hp : p ∈ C.passages) :
      G.childPassageCharge D P W B entry exit f g p =
        G.passageArcCost D P W B entry exit p + (inFee p.1 + outFee p.2) := by
    unfold childPassageCharge inFee outFee
    rw [← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro L _
    rw [← C.passages_adjacent p hp]
    split <;> simp_all
  have hIn : (C.passages.map (fun p => inFee p.1)).sum = (C.2.arcs.map inFee).sum := by
    rw [← C.passages_in, List.map_map]
    rfl
  have hOut := C.sum_outgoing_ports outFee
  have hEdge' := List.map_congr_left (fun e he' => (hEdge e he').trans (by rw [he]))
  have hφ := C.2.sum_potential φ
  rw [R.cost, hEdge', List.map_congr_left hP]
  change _ = multisetCost base C.2.counts + _
  rw [C.2.multisetCost_eq_arc_sum]
  simp only [List.sum_map_add, hIn, hOut, hφ, sub_self, add_zero]
  ring

private theorem childEndpointCost_add (f g f' g' : Finset V → V → ℝ) (e : Pa) :
    G.childEndpointCost D W B entry exit (fun L u => f L u + f' L u) (fun L u => g L u + g' L u) e =
    G.childEndpointCost D W B entry exit f g e + G.childEndpointCost D W B entry exit f' g' e := by
  unfold childEndpointCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  by_cases hi : (N).enters (G.survivingShore D W B L) e <;>
    by_cases ho : (N).enters (G.survivingShore D W B L)ᶜ e <;> simp [hi, ho] <;> ring

def correctionFee (lam : ℝ) (τ d : Finset V → ℝ) (price : Finset V → V → ℝ) (L : Finset V) (u : V) : ℝ :=
  D.endpointWeight G L u - τ L * d L / 2 + lam * price L u

theorem terminal_circuit_price [Fintype J] (C : (N).Circuit)
    (R : G.RegionCircuitLift D P W B entry exit hW C)
    (lam : ℝ) (τ d : Finset V → ℝ) (a b : Finset V → V → ℝ) :
    multisetCost (D.arcCost G) R.circuit.counts =
      multisetCost (G.privateAdjustedObjective D W B entry exit lam τ d a b
        (G.returnResidual D P W entry exit hW)) C.counts +
      (C.passages.map (G.childPassageCharge D P W B entry exit
        (G.correctionFee D lam τ d a) (G.correctionFee D lam τ d b))).sum := by
  apply G.restored_circuit_price D P W B entry exit hW C R _ _ _ (G.returnPotential D W B entry)
  intro e _
  rw [G.region_edge_price D P W B entry exit hW, G.adjusted_eq D W B entry exit]
  let f := fun L u => τ L * d L / 2 - lam * a L u
  let g := fun L u => τ L * d L / 2 - lam * b L u
  have he : G.childEndpointCost D W B entry exit (fun L u => D.endpointWeight G L u)
      (fun L u => D.endpointWeight G L u) e =
      G.childEndpointCost D W B entry exit f g e +
      G.childEndpointCost D W B entry exit (G.correctionFee D lam τ d a) (G.correctionFee D lam τ d b) e := by
    rw [← G.childEndpointCost_add D W B entry exit]
    congr 1 <;> funext L u <;> dsimp [f, g, correctionFee] <;> ring
  rw [he]
  dsimp [f, g]
  ring

def localFee (L : Finset V) (u : V) : ℝ := D.weight L + D.endpointWeight G L u

theorem local_circuit_price [Fintype J] (C : (N).Circuit)
    (R : G.RegionCircuitLift D P W B entry exit hW C) (rank : Qv → ℕ)
    (hcuts : G.RespectsSurvivingCuts D W B rank)
    (houtside : ∀ v ∈ C.2.vertices, v ∉ privateBackboneVertices G D W B)
    (hneut : ∀ e ∈ C.2.arcs, pairedExteriorRank rank ((N).tail e) = pairedExteriorRank rank ((N).head e)) :
    multisetCost (D.arcCost G) R.circuit.counts =
      (C.passages.map (G.childPassageCharge D P W B entry exit (G.localFee D) (G.localFee D))).sum := by
  have hc := G.restored_circuit_price D P W B entry exit hW C R (fun _ => 0)
    (G.localFee D) (G.localFee D) (fun _ => 0) ?_
  · simpa [multisetCost, cost] using hc
  intro e he
  rcases e with e | ⟨j, c⟩
  · rw [G.region_edge_price D P W B entry exit hW]
    simp only [pairedExterior, returnPotential, sub_self, add_zero, zero_add]
    have hc :
        G.survivingCutCost D W B entry exit (.inl e) =
        G.childEndpointCost D W B entry exit (fun L _ => D.weight L) (fun L _ => D.weight L) (.inl e) := by
      let u := (Kq).tail e
      let v := (Kq).head e
      have ht := houtside (.inl u) (C.2.endpoints_mem he).1
      have hh := houtside (.inl v) (C.2.endpoints_mem he).2
      have hr : rank u = rank v := Nat.succ.inj (hneut (.inl e) he)
      let f := fun L => if (N).enters (G.survivingShore D W B L) (.inl e) ∨
        (N).enters (G.survivingShore D W B L)ᶜ (.inl e) then D.weight L else 0
      have hsubset : (kids) ⊆ (keep) := fun L hL => G.child_survives D W B hL
      have hsum : (∑ L ∈ (kids), f L) = ∑ L ∈ (keep), f L := by
        apply Finset.sum_subset hsubset
        intro L hL hnot
        have hhit := ((Finset.mem_filter.mp hL).2).resolve_right hnot
        have hmem := hcuts L hL hhit u v (fun h => ht (Or.inl ⟨u, h, rfl⟩))
          (fun h => hh (Or.inl ⟨v, h, rfl⟩)) hr
        have heq : ((Sum.inl u : Qv ⊕ J) ∈ G.survivingShore D W B L) ↔
            (Sum.inl v : Qv ⊕ J) ∈ G.survivingShore D W B L := by simpa [survivingShore] using hmem
        have hno : ¬ ((N).enters (G.survivingShore D W B L) (.inl e) ∨
            (N).enters (G.survivingShore D W B L)ᶜ (.inl e)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h1 (heq.mpr h2)
          · exact h1 (fun h => h2 (heq.mp h))
        exact if_neg hno
      unfold survivingCutCost childEndpointCost
      change (∑ L ∈ (keep), f L) = _
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro L _
      unfold f
      by_cases h1 : (N).enters (G.survivingShore D W B L) (.inl e) <;>
        by_cases h2 : (N).enters (G.survivingShore D W B L)ᶜ (.inl e)
      · exact (h1.1 (not_not.mp h2.1)).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hc]
    unfold localFee
    rw [G.childEndpointCost_add D W B entry exit]
  · obtain ⟨ht, hh⟩ := C.2.endpoints_mem he
    cases c
    · exact (houtside (.inr j) hh (Or.inr ⟨j, rfl⟩)).elim
    · exact (houtside (.inr j) ht (Or.inr ⟨j, rfl⟩)).elim

theorem childShore_lookup {L : Finset V} (hL : L ∈ (kids)) (z : Qv ⊕ J) :
    z ∈ G.survivingShore D W B L ↔ G.quotientChild D W B z = some ⟨L, hL⟩ := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨u, hu⟩ := missed_child_image_singleton D.laminar hL
    rw [hu] at hq
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact G.quotientChild_of_image D W B ⟨L, hL⟩ q hu
  · intro h
    obtain ⟨q, rfl, hq⟩ := G.quotientChild_image D W B h
    exact ⟨q, hq.symm ▸ Set.mem_singleton q, rfl⟩

theorem passage_charge_none (f g : Finset V → V → ℝ) (p : Pa × Pa)
    (hadj : (N).head p.1 = (N).tail p.2)
    (h : G.quotientChild D W B ((N).head p.1) = none) :
    G.childPassageCharge D P W B entry exit f g p = 0 := by
  have hnil := G.regionPassage_uncharged D P W B entry exit p.1 p.2 hadj h
  unfold childPassageCharge passageArcCost passageRouteArcs
  simp only [dif_pos hadj, Function.comp_apply]
  rw [hnil]
  simp only [List.map_nil, List.sum_nil, zero_add]
  apply Finset.sum_eq_zero
  intro L hL
  apply if_neg
  intro hm
  rw [(G.childShore_lookup D W B hL _).mp hm] at h
  cases h

theorem passage_charge_some (f g : Finset V → V → ℝ) (p : Pa × Pa)
    (hadj : (N).head p.1 = (N).tail p.2)
    (L : ↥(kids)) (h : G.quotientChild D W B ((N).head p.1) = some L) :
    ∃ (u v : ↥(L.1 : Set V)),
      u.1 = (pairedTarget (G.quotientTarget D W B) entry p.1).1 ∧
      v.1 = (pairedSource (G.quotientSource D W B) entry exit p.2).1 ∧
      (G.regionPassage D P W B entry exit p.1 p.2 hadj).vertices =
        (P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩ u v).vertices ∧
      G.childPassageCharge D P W B entry exit f g p =
        multisetCost (D.arcCost G) (P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩ u v).counts +
        f L.1 u.1 + g L.1 v.1 := by
  obtain ⟨q, hq, hL⟩ := G.quotientChild_image D W B h
  obtain ⟨hu, hv, hroute⟩ := G.regionPassage_child D P W B entry exit L q hL p.1 p.2 hq (hadj.symm.trans hq)
  refine ⟨⟨_, hu⟩, ⟨_, hv⟩, rfl, rfl, congrArg Walk.vertices hroute, ?_⟩
  unfold childPassageCharge passageArcCost passageRouteArcs
  simp only [dif_pos hadj, Function.comp_apply]
  rw [hroute, ← Walk.multisetCost_eq_arc_sum]
  rw [Finset.sum_eq_single_of_mem L.1 L.2]
  · rw [if_pos ((G.childShore_lookup D W B L.2 _).mpr h)]
    exact (add_assoc _ _ _).symm
  · intro M hM hne
    apply if_neg
    intro hm
    have he := Option.some.inj (((G.childShore_lookup D W B hM _).mp hm).symm.trans h)
    exact hne (congrArg Subtype.val he)

end
end ATSP.Network
