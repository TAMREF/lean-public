import ATSP.LaminarComparison

open scoped BigOperators
open Classical

namespace ATSP.Network

set_option maxHeartbeats 400000
set_option quotPrecheck false

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

noncomputable section

local instance {U : Type} [Fintype U] (s : Set U) : Fintype ↥s := Fintype.ofFinite _

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)

/-- The two canonical transportation optima and the diameter seed of a
proper region. Both the fractional return and the forward dual are kept. -/
structure ProperTransport (L : Finset V) (hL : L ∈ D.family) where
  diameter : ℝ
  diameterNonneg : 0 ≤ diameter
  upper : ∀ u v, P.augmentedCost G D ⟨L, Or.inl hL⟩ u v ≤ diameter
  seed : G.Backbone
  seedInside : seed.vertices ⊆ (↑L : Set V)
  seedCost : multisetCost (D.arcCost G) seed.arcs ≤ 2 * diameter
  seedCoverage : diameter ≤ D.regionCoverage G L seed
  forward : Coupling (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
  reverse : Coupling (fun v => (D.exitMass G L v : ℝ)) (fun u => (D.entryMass G L u : ℝ))
  mass : ↥(L : Set V) → ↥(L : Set V) → ℚ
  massEq : ∀ v u, reverse.mass v u = (mass v u : ℝ)
  a : ↥(L : Set V) → ℝ
  b : ↥(L : Set V) → ℝ
  aUpper : ∀ u, a u ≤ diameter / 2
  bUpper : ∀ v, b v ≤ diameter / 2
  dualFeasible : ∀ u v, a u + b v ≤
    multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ u v).counts
  dualValue : endpointValue (fun u => (D.entryMass G L u : ℝ))
      (fun v => (D.exitMass G L v : ℝ)) a b =
    transportCost forward.mass (fun u v => multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ u v).counts)
  reverseOptimal : ∀ Q : Coupling (fun v => (D.exitMass G L v : ℝ)) (fun u => (D.entryMass G L u : ℝ)),
    transportCost reverse.mass (fun v u => multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ v u).counts) ≤
    transportCost Q.mass (fun v u => multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ v u).counts)
  forwardBound : transportCost forward.mass
      (fun u v => multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ u v).counts) +
    endpointValue (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
      (fun u => D.endpointWeight G L u.1) (fun v => D.endpointWeight G L v.1) ≤ diameter
  reverseBound : transportCost reverse.mass
      (fun v u => multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ v u).counts) +
    endpointValue (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
      (fun u => D.endpointWeight G L u.1) (fun v => D.endpointWeight G L v.1) ≤ diameter

theorem LaminarPaths.proper_transport (lp : TransportationLP) (L : Finset V) (hL : L ∈ D.family) :
    Nonempty (G.ProperTransport D P L hL) := by
  obtain ⟨d, B, -, hu, hd, hi, -, hc, hcov⟩ :=
    P.diameter_seed G D ⟨L, Or.inl hL⟩ (D.laminar.1 L hL)
  obtain ⟨Qf, Qr, mass, a, b, hm, ha, hb, hfeas, hv, hopt, hf, hr⟩ :=
    LaminarPaths.transport_values G lp D P L hL d hu
  exact ⟨⟨d, hd, hu, B, hi, hc, hcov, Qf, Qr, mass, hm, a, b,
    fun u => (ha u).2, fun v => (hb v).2, hfeas, hv, hopt, hf, hr⟩⟩

namespace ProperTransport

variable {G D P} {L : Finset V} {hL : L ∈ D.family} (T : G.ProperTransport D P L hL)

def F : ℝ := transportCost T.forward.mass
  (fun u v => multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ u v).counts)

def R : ℝ := transportCost T.reverse.mass
  (fun v u => multisetCost (D.arcCost G) (P.path ⟨L, Or.inl hL⟩ v u).counts)

def μ (_ : G.ProperTransport D P L hL) : ℝ := endpointValue (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
  (fun u => D.endpointWeight G L u.1) (fun v => D.endpointWeight G L v.1)

theorem F_nonneg : 0 ≤ T.F := by
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (T.forward.nonneg u v)
    (Finset.sum_nonneg fun e _ => mul_nonneg (D.arcCost_nonneg G e) (by positivity))

def inflation (p : Parameters) : ℝ :=
  p.inflation (T.F / T.diameter) (T.R / T.diameter) (T.μ / T.diameter)

theorem inflation_ge_lambda (p : Parameters) (hp : p.Valid) (hθ : p.θ = 3 / 4) :
    p.lambda ≤ T.inflation p := by
  have hq : 0 < p.q := by linarith [hp.q_gt_one]
  have h8 : 8 ≤ p.q := by
    have hc := hp.θ_le
    rw [hθ, Parameters.c₀] at hc
    have hdiv : (2 : ℝ) / p.q ≤ 1 / 4 := by linarith
    linarith [(div_le_iff₀ hq).mp hdiv]
  have hl : p.lambda ≤ 3 / 4 := by
    unfold Parameters.lambda
    apply (div_le_iff₀ (sub_pos.mpr hp.q_gt_one)).mpr
    linarith
  have hcut : 3 / 4 ≤ p.cutoff (T.F / T.diameter) (T.R / T.diameter) (T.μ / T.diameter) :=
    hθ ▸ hp.θ_le.trans (le_max_left ..)
  have hmul := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 1 + p.lambda by linarith [hp.lambda_pos])
  unfold inflation Parameters.inflation
  nlinarith [hp.lambda_pos]

end ProperTransport

variable (W : Finset V) (B : G.Backbone)

local notation "C" => children D.family W (B.vertexFinset G)
local notation "Q" => MissedQuotient D.family W (B.vertexFinset G) D.laminar
local notation "π" => missedPort D.family W (B.vertexFinset G) D.laminar
local notation "K" => missedNetwork G D.family W (B.vertexFinset G) D.laminar

abbrev ChildTransports :=
  ∀ (L : Finset V) (hL : L ∈ (C)), G.ProperTransport D P L (missed_child_data hL).1

noncomputable def LaminarPaths.childTransports (lp : TransportationLP) : G.ChildTransports D P W B :=
  fun L hL => Classical.choice (P.proper_transport G D lp L (missed_child_data hL).1)

namespace ChildTransports

variable {G D P W B} (T : G.ChildTransports D P W B)

def diameter (L : Finset V) : ℝ :=
  if h : L ∈ (C) then (T L h).diameter else 0

def forwardValue (L : Finset V) : ℝ :=
  if h : L ∈ (C) then (T L h).F else 0

def inflation (p : Parameters) (L : Finset V) : ℝ :=
  if h : L ∈ (C) then (T L h).inflation p else 0

def a (L : Finset V) (u : V) : ℝ :=
  if h : L ∈ (C) then if hu : u ∈ L then (T L h).a ⟨u, hu⟩ else 0 else 0

def b (L : Finset V) (v : V) : ℝ :=
  if h : L ∈ (C) then if hv : v ∈ L then (T L h).b ⟨v, hv⟩ else 0 else 0

theorem dualValue (L : Finset V) (hL : L ∈ (C)) :
    endpointValue (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
      (fun u => T.a L u.1) (fun v => T.b L v.1) = T.forwardValue L := by
  have ha (u : ↥(L : Set V)) : T.a L u.1 = (T L hL).a u := by simp [a, hL]
  have hb (v : ↥(L : Set V)) : T.b L v.1 = (T L hL).b v := by simp [b, hL]
  rw [funext ha, funext hb, forwardValue, dif_pos hL]
  exact (T L hL).dualValue

end ChildTransports

variable {J : Type} [Fintype J] (entry exit : J → {v // v ∈ W})
variable (root : MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar ⊕ J)

local notation "N" => pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J)
local notation "B₀" => privateBackboneVertices G (J := J) D W B
local notation "Y" => withVirtualBackbone (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J)) (privateBackboneVertices G (J := J) D W B) root
local notation "Z" => contractedChildVertices G (J := J) D W B
local notation "E" => (G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool)) ⊕ (↥(privateBackboneVertices G (J := J) D W B) × Bool)

/-- Recover the child represented by a real quotient vertex. -/
def quotientChild (z : (Q) ⊕ J) : Option ↥(C) :=
  if h : z ∈ (Z) then
    let child : ∃ L : ↥(C), ∃ q, z = .inl q ∧
        missedImage D.family W (B.vertexFinset G) D.laminar L.1 = {q} := by
      obtain ⟨q, ⟨L, hL, hq⟩, rfl⟩ := h
      exact ⟨⟨L, hL⟩, q, rfl, hq⟩
    some (Classical.choose child)
  else none

omit [Fintype J] in
theorem quotientChild_image {z : (Q) ⊕ J} {L : ↥(C)}
    (h : G.quotientChild D W B z = some L) :
    ∃ q, z = .inl q ∧ missedImage D.family W (B.vertexFinset G) D.laminar L.1 = {q} := by
  unfold quotientChild at h
  split at h
  next hz =>
    simp only [Option.some.injEq] at h
    rw [← h]
    exact Classical.choose_spec (p := fun M : ↥(C) => ∃ q, z = .inl q ∧
      missedImage D.family W (B.vertexFinset G) D.laminar M.1 = {q}) _
  next => cases h

omit [Fintype J] in
theorem quotientChild_of_image (L : ↥(C)) (q : (Q))
    (hq : missedImage D.family W (B.vertexFinset G) D.laminar L.1 = {q}) :
    G.quotientChild D W B (Sum.inl q : (Q) ⊕ J) = some L := by
  have hz : (Sum.inl q : (Q) ⊕ J) ∈ (Z) := ⟨q, ⟨L.1, L.2, hq⟩, rfl⟩
  cases h : G.quotientChild D W B (Sum.inl q : (Q) ⊕ J) with
  | none =>
    unfold quotientChild at h
    simp only [dif_pos hz] at h
    cases h
  | some M =>
    obtain ⟨q', he, hm⟩ := G.quotientChild_image D W B h
    obtain rfl := Sum.inl.inj he
    have hsurv : M.1 ∈ survivingDescendants D.family W (B.vertexFinset G) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(missed_child_data M.2).1, (missed_child_data M.2).2.1⟩, Or.inr M.2⟩
    obtain ⟨u, hu⟩ := D.laminar.1 L.1 (missed_child_data L.2).1
    let w : {v // v ∈ W} := ⟨u, (missed_child_data L.2).2.1.le hu⟩
    have hw : (π) w ∈ missedImage D.family W (B.vertexFinset G) D.laminar L.1 :=
      ⟨w, hu, rfl⟩
    have hw' : u ∈ missedRealCut D.family W (B.vertexFinset G) D.laminar
        (missedImage D.family W (B.vertexFinset G) D.laminar M.1) := ⟨w.2, by rwa [hm, ← hq]⟩
    rw [survivingDescendant_cut D.laminar hsurv] at hw'
    congr 1
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (child_disjoint D.laminar M.2 L.2 hne) hw' hu

/-- The original arrival port of a quotient arc ending at a real vertex. -/
def quotientHeadPort : (E) → Option V
  | .inl (.inl e) => some (G.head e.1)
  | .inl (.inr (j, true)) => some (entry j).1
  | _ => none

/-- The original departure port of a quotient arc starting at a real vertex. -/
def quotientTailPort : (E) → Option V
  | .inl (.inl e) => some (G.tail e.1)
  | .inl (.inr (j, false)) => some (exit j).1
  | _ => none

variable (T : G.ChildTransports D P W B) (θ : ℝ)

def childRawPrice (z : (Q) ⊕ J) : ℝ :=
  match G.quotientChild D W B z with
  | none => 0
  | some L => 2 * D.weight L.1 + (T L.1 L.2).diameter

def childBaseline (z : (Q) ⊕ J) : ℝ :=
  match G.quotientChild D W B z with
  | none => 0
  | some L => 2 * D.weight L.1 + θ * (T L.1 L.2).diameter

/-- The merging procedure compares the actual augmented cost of the
canonical passage with the baseline at that child. -/
def childPassagePrice (e : (E) × (E)) : ℝ :=
  match G.quotientChild D W B ((Y).head e.1) with
  | none => 0
  | some L =>
    let d := (T L.1 L.2).diameter
    let actual := match G.quotientHeadPort D W B entry e.1, G.quotientTailPort D W B exit e.2 with
      | some u, some v =>
        if hu : u ∈ L.1 then if hv : v ∈ L.1 then
          P.augmentedCost G D ⟨L.1, Or.inl (missed_child_data L.2).1⟩ ⟨u, hu⟩ ⟨v, hv⟩
        else 0 else 0
      | _, _ => 0
    2 * D.weight L.1 + max (θ * d) actual

omit [Fintype J] in
private theorem child_passage_bounds (hθ : θ ≤ 1) (e : (E) × (E)) :
    G.childBaseline D P W B T θ ((Y).head e.1) ≤
        G.childPassagePrice D P W B entry exit root T θ e ∧
      G.childPassagePrice D P W B entry exit root T θ e ≤
        G.childRawPrice D P W B T ((Y).head e.1) := by
  unfold childBaseline childPassagePrice childRawPrice
  cases G.quotientChild D W B ((Y).head e.1) with
  | none => exact ⟨le_rfl, le_rfl⟩
  | some L =>
    dsimp only
    have hd := (T L.1 L.2).diameterNonneg
    apply And.intro (add_le_add_right (le_max_left ..) _)
    apply add_le_add_right
    apply max_le (mul_le_of_le_one_left hd hθ)
    split
    next u v he ht =>
      split
      next hu =>
        split
        next hv => exact (T L.1 L.2).upper ⟨u, hu⟩ ⟨v, hv⟩
        next => exact hd
      next => exact hd
    next => exact hd

variable (hroot : root ∈ privateBackboneVertices G (J := J) D W B)

local notation "B'" => virtualBackbone (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J)) (privateBackboneVertices G (J := J) D W B) root hroot

/-- The output of the actual cover-and-merge call on a region quotient.
The two terminal lists preserve the pairing in the split cover. -/
structure RegionMerge (data : (Y).MergeCoverInput (B')) (α comparison : ℝ) where
  localCircuits : List (Y).Circuit
  terminalLocal : List (Y).Circuit
  terminalSplit : List (Y).coverSplit.Circuit
  localValid : ∀ circuit ∈ localCircuits ++ terminalLocal, (Y).LocalMergeCircuit (B') data circuit
  connected : ∀ v, (Y).weakReach ((B').arcs +
    ((localCircuits.map Circuit.counts).sum +
      (coverProjection (terminalSplit.map Circuit.counts).sum + (terminalLocal.map Circuit.counts).sum)))
    (B').root v
  terminalDegree : ∀ v ∈ (Z), (Y).indegree
    (coverProjection (terminalSplit.map Circuit.counts).sum + (terminalLocal.map Circuit.counts).sum) v ≤ 4
  terminalCost : multisetCost data.objective
    (coverProjection (terminalSplit.map Circuit.counts).sum + (terminalLocal.map Circuit.counts).sum)
    ≤ 2 * comparison
  allowed : ∀ e, 0 < (terminalSplit.map Circuit.counts).sum e →
    (Y).CoverSplitAllowed data.x data.rank (B').vertices e
  localCost : ∀ envelope : (Q) ⊕ J → ℝ, (∀ v, G.childBaseline D P W B T θ v ≤ envelope v) →
    (∀ circuit ∈ localCircuits, ∀ e ∈ circuit.passages,
      G.childPassagePrice D P W B entry exit root T θ e ≤ envelope ((Y).head e.1)) →
    (localCircuits.map ((Y).passageCost (G.childPassagePrice D P W B entry exit root T θ))).sum ≤
      α * ∑ v, envelope v

private theorem run_region_merge (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (rounding : BoundedCirculationRounding)
    (data : (Y).MergeCoverInput (B')) (hdesignated : data.designated = (Z))
    (γ ε : ℝ) (hγ : 1 < γ) (hε : 0 < ε) (hε' : ε < 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hr : 1 / ((γ - 1) * θ) ≤ 1) :
    Nonempty (G.RegionMerge D P W B entry exit root T θ hroot data
      (mergingCoefficient γ ε θ) (cost data.objective (fun e => (data.x e : ℝ)))) := by
  have hraw (z : (Q) ⊕ J) : 0 ≤ G.childRawPrice D P W B T z := by
    unfold childRawPrice
    cases G.quotientChild D W B z with
    | none => exact le_rfl
    | some L =>
      exact add_nonneg (mul_nonneg (by norm_num) (D.positive _ (missed_child_data L.2).1).le)
        (T L.1 L.2).diameterNonneg
  have hbaseline (z : (Q) ⊕ J) :
      θ * G.childRawPrice D P W B T z ≤ G.childBaseline D P W B T θ z := by
    unfold childRawPrice childBaseline
    cases G.quotientChild D W B z with
    | none => simp
    | some L =>
      dsimp only
      have h := mul_le_of_le_one_left (D.positive _ (missed_child_data L.2).1).le hθ'
      nlinarith
  have hzero (e : (E) × (E)) (he : (Y).head e.1 ∉ data.designated) :
      G.childPassagePrice D P W B entry exit root T θ e ≤ 0 := by
    rw [hdesignated] at he
    simp [childPassagePrice, quotientChild, he]
  obtain ⟨H, L, S, hv, hc, hd, hcost, ha, hlocal⟩ := (Y).merge_with_stored_passages
    lp maxflow rounding (B') data γ ε θ hγ hε hε' hθ hr
    (G.childRawPrice D P W B T) (G.childBaseline D P W B T θ)
    (G.childPassagePrice D P W B entry exit root T θ)
    hraw hbaseline (G.child_passage_bounds D P W B entry exit root T θ hθ') hzero
  exact ⟨⟨H, L, S, hv, hc, fun v h => (hd v (hdesignated.symm ▸ h)).1, hcost, ha, hlocal⟩⟩

/-- The return labels, their original ports and their fractional masses.
A proper region uses the rational reverse optimum. At the top there are
no labels. -/
structure RegionReturns (U : G.LaminarRegion D) (J : Type) [Fintype J] where
  entry : J → {v // v ∈ U.1}
  exit : J → {v // v ∈ U.1}
  mass : J → ℚ
  pos : ∀ j, 0 < mass j
  entryMarginal : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G U.1 ⟨u.1, u.2⟩
  exitMarginal : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G U.1 ⟨u.1, u.2⟩
  proper : J → (↑U.1 : Set V) ≠ Set.univ
  cost : (∑ j, (mass j : ℝ) * (multisetCost (D.arcCost G) (P.path U (exit j) (entry j)).counts -
    (D.endpointWeight G U.1 (exit j).1 + D.endpointWeight G U.1 (entry j).1))) = P.regionExterior G D U

def ProperTransport.returns (hW : W ∈ D.family) (transport : G.ProperTransport D P W hW) :
    G.RegionReturns D P ⟨W, Or.inl hW⟩ (ReturnLabel transport.mass) where
  entry j := j.1.2
  exit j := j.1.1
  mass j := transport.mass j.1.1 j.1.2
  pos j := j.2
  entryMarginal := (reverse_label_marginals (D.entryMass G W) (D.exitMass G W)
    transport.reverse transport.mass transport.massEq).1
  exitMarginal := (reverse_label_marginals (D.entryMass G W) (D.exitMass G W)
    transport.reverse transport.mass transport.massEq).2
  proper _ := D.proper W hW
  cost := P.reverse_label_cost G D ⟨W, Or.inl hW⟩ hW transport.reverse transport.mass
    transport.massEq transport.reverseOptimal

def LaminarPaths.top_returns (hW : W = Finset.univ) : G.RegionReturns D P ⟨W, Or.inr hW⟩ Empty where
  entry := Empty.elim
  exit := Empty.elim
  mass := Empty.elim
  pos j := j.elim
  entryMarginal := by intro u; simp [StronglyLaminar.entryMass, enters, hW]
  exitMarginal := by intro u; simp [StronglyLaminar.exitMass, enters, hW]
  proper := Empty.elim
  cost := by
    rw [P.regionExterior_top G D _ hW]
    simp

/-- Apply the proved cover and merge to a positive-volume region. The
comparison is the manuscript's original exterior, coverage, and child
costs. The empty exterior at the top uses the same construction. -/
theorem LaminarPaths.merge_region
    (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (rounding : BoundedCirculationRounding) (witness : LaminarWitnessExistence)
    (p : Parameters) (hp : p.Valid) (hθ : p.θ = 3 / 4)
    (γ ε : ℝ) (hγ : 1 < γ) (hε : 0 < ε) (hε' : ε < 1)
    (hr : 1 / ((γ - 1) * p.θ) ≤ 1) (hα : p.α = mergingCoefficient γ ε p.θ)
    (hW : W ∈ D.family ∨ W = Finset.univ) (hvol : 0 < D.regionVolume G W)
    (r : {v // v ∈ W}) (hrB : r.1 ∈ B.vertices)
    (returns : G.RegionReturns D P ⟨W, hW⟩ J) (T : G.ChildTransports D P W B) :
    let exterior (j : J) :=
      multisetCost (D.arcCost G) (P.path ⟨W, hW⟩ (returns.exit j) (returns.entry j)).counts -
        (D.endpointWeight G W (returns.exit j).1 + D.endpointWeight G W (returns.entry j).1)
    let objective := G.privateAdjustedObjective D W B returns.entry returns.exit p.lambda
      (T.inflation p) T.diameter T.a T.b exterior
    let paired := pairedExterior (K) ((π) ∘ returns.entry) ((π) ∘ returns.exit) (id : J → J)
    let vertices := privateBackboneVertices G (J := J) D W B
    let root := Sum.inl ((π) r)
    let hroot := G.privateBackbone_root (J := J) D W B r hrB
    let virtual := paired.virtualBackbone vertices root hroot
    ∃ data : (paired.withVirtualBackbone vertices root).MergeCoverInput virtual,
      data.x = Sum.elim (pairedExteriorFlow (fun a => D.x a.1) returns.mass) (fun _ => 0) ∧
      data.objective = Sum.elim objective (fun _ => 0) ∧
      data.designated = contractedChildVertices G D W B ∧
      (∃ rank, data.rank = pairedExteriorRank rank ∧ G.RespectsSurvivingCuts D W B rank) ∧
      Nonempty (G.RegionMerge D P W B returns.entry returns.exit root T p.θ hroot data p.α
        (P.regionExterior G D ⟨W, hW⟩ + D.regionCoverage G W B +
          ∑ L ∈ (C), (2 * D.weight L + T.inflation p L * T.diameter L - p.lambda * T.forwardValue L))) := by
  have hsize : 2 ≤ W.card := by
    have hne : (descendants D.family W).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [StronglyLaminar.regionVolume, ATSP.volume, h] at hvol
    obtain ⟨L, hL⟩ := hne
    obtain ⟨hLf, hLW⟩ := Finset.mem_filter.mp hL
    have h := Finset.card_lt_card hLW
    have hLpos := Finset.card_pos.mpr (D.laminar.1 L hLf)
    omega
  let exterior (j : J) :=
    multisetCost (D.arcCost G) (P.path ⟨W, hW⟩ (returns.exit j) (returns.entry j)).counts -
      (D.endpointWeight G W (returns.exit j).1 + D.endpointWeight G W (returns.entry j).1)
  let objective := G.privateAdjustedObjective D W B returns.entry returns.exit p.lambda
    (T.inflation p) T.diameter T.a T.b exterior
  have hτ (L : Finset V) (hL : L ∈ (C)) : p.lambda ≤ T.inflation p L := by
    simpa only [ChildTransports.inflation, dif_pos hL] using (T L hL).inflation_ge_lambda p hp hθ
  have hd (L : Finset V) (hL : L ∈ (C)) : 0 ≤ T.diameter L := by
    simpa only [ChildTransports.diameter, dif_pos hL] using (T L hL).diameterNonneg
  have ha (L : Finset V) (hL : L ∈ (C)) (u : V) : T.a L u ≤ T.diameter L / 2 := by
    by_cases hu : u ∈ L
    · simpa only [ChildTransports.a, ChildTransports.diameter, dif_pos hL, dif_pos hu] using
        (T L hL).aUpper ⟨u, hu⟩
    · simpa only [ChildTransports.a, dif_pos hL, dif_neg hu] using div_nonneg (hd L hL) (show 0 ≤ (2 : ℝ) by norm_num)
  have hb (L : Finset V) (hL : L ∈ (C)) (v : V) : T.b L v ≤ T.diameter L / 2 := by
    by_cases hv : v ∈ L
    · simpa only [ChildTransports.b, ChildTransports.diameter, dif_pos hL, dif_pos hv] using
        (T L hL).bUpper ⟨v, hv⟩
    · simpa only [ChildTransports.b, dif_pos hL, dif_neg hv] using div_nonneg (hd L hL) (show 0 ≤ (2 : ℝ) by norm_num)
  obtain ⟨data, hx, hobj, hz, hcuts⟩ := G.region_merge_input D W B returns.entry returns.exit returns.mass
    witness hW hsize returns.proper r hrB returns.pos returns.entryMarginal returns.exitMarginal objective
    (G.privateAdjustedObjective_local_nonneg D W B returns.entry returns.exit p.lambda (T.inflation p) T.diameter
      T.a T.b exterior hp.lambda_pos.le hτ hd ha hb)
  refine ⟨data, hx, hobj, hz, hcuts, ?_⟩
  have hcomparison := P.quotient_comparison G D ⟨W, hW⟩ B returns.entry returns.exit returns.mass exterior
    returns.entryMarginal returns.exitMarginal returns.cost p.lambda (T.inflation p) T.diameter T.forwardValue
    T.a T.b T.dualValue
  have hθpos : 0 < p.θ := by rw [hθ]; norm_num
  have hθle : p.θ ≤ 1 := by rw [hθ]; norm_num
  have h := G.run_region_merge D P W B returns.entry returns.exit (Sum.inl ((π) r)) T p.θ
    (G.privateBackbone_root D W B r hrB) lp maxflow rounding data hz γ ε hγ hε hε' hθpos hθle hr
  rw [← hα] at h
  have heq : cost data.objective (fun e => (data.x e : ℝ)) =
      cost objective (fun e => ((pairedExteriorFlow (fun a => D.x a.1) returns.mass e : ℚ) : ℝ)) := by
    rw [hx, hobj]
    unfold cost
    rw [Fintype.sum_sum_type]
    simp
  rw [heq, hcomparison] at h
  exact h

end
end ATSP.Network
