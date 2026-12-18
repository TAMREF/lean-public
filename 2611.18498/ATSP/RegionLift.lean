import ATSP.RegionBudget

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J] (G : Network V A)

local instance {U : Type} [Fintype U] (s : Set U) : Fintype ↥s := Fintype.ofFinite _

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
variable (W : Finset V) (B : G.Backbone)
variable (entry exit : J → {v // v ∈ W})
variable (hW : W ∈ D.family ∨ W = Finset.univ)
variable (r : {v // v ∈ W}) (hr : r.1 ∈ B.vertices)

local notation "kids" => children D.family W (B.vertexFinset G)
local notation "Qv" => MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar
local notation "Kq" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "N" => pairedExterior (Kq)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
  (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J)
local notation "Pa" => (G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool))
local notation "Row" => RestoredRegionCircuit G D P W B entry exit hW
local notation "uPort" => (pairedTarget (quotientTarget G D W B) entry)
local notation "vPort" => (pairedSource (quotientSource G D W B) entry exit)

omit [Fintype J] in
private theorem actual_counts_feasible (rows : List (Row)) :
    G.Balanced (rows.map (fun C => C.2.circuit.counts)).sum ∧
      G.inside (rows.map (fun C => C.2.circuit.counts)).sum (↑W : Set V) := by
  induction rows with
  | nil => exact ⟨by simp [Balanced, indegree, outdegree], by simp [inside]⟩
  | cons C rows ih =>
    refine ⟨G.balanced_add C.2.circuit.2.balanced ih.1, ?_⟩
    intro e he
    change 0 < C.2.circuit.counts e + (rows.map (fun C => C.2.circuit.counts)).sum e at he
    by_cases h : 0 < C.2.circuit.counts e
    · exact C.2.inside e h
    · exact ih.2 e (by omega)

variable {T : G.ChildTransports D P W B} {p : Parameters}
variable {rank : MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar → ℕ}

local notation "obj" => privateAdjustedObjective G D W B entry exit p.lambda (ChildTransports.inflation T p)
  (ChildTransports.diameter T) (ChildTransports.a T) (ChildTransports.b T)
  (returnResidual G D P W entry exit hW)

variable (M : G.MergedRegionCircuits D P W B entry exit hW r hr T p.θ
  (G.privateAdjustedObjective D W B entry exit p.lambda (T.inflation p) T.diameter T.a T.b
    (G.returnResidual D P W entry exit hW)) rank p.α
  (P.regionExterior G D ⟨W, hW⟩ + D.regionCoverage G W B +
    ∑ L ∈ children D.family W (B.vertexFinset G), (2 * D.weight L + T.inflation p L * T.diameter L - p.lambda * T.forwardValue L)))

set_option maxHeartbeats 800000 in
include M in
/-- Complete each missed child using the largest retained passage to
measure coverage. The resulting recursive step uses the actual restored
arcs, the selected child seeds, and the proved merge bounds. -/
theorem lifted_region_from_merge (hp : p.Valid) (hcuts : G.RespectsSurvivingCuts D W B rank) :
    Nonempty (G.LiftedStep (P.regionData G D) (D.arcCost G) p ⟨W, hW⟩ B) := by
  let localArcs := (M.localRows.map (fun C => C.2.circuit.counts)).sum
  let terminalArcs := (M.terminalRows.map (fun C => C.2.circuit.counts)).sum
  have hLocal := G.actual_counts_feasible D P W B entry exit hW M.localRows
  have hTerminal := G.actual_counts_feasible D P W B entry exit hW M.terminalRows
  have hF : G.Balanced (B.arcs + M.retainedCounts) := by
    unfold MergedRegionCircuits.retainedCounts
    rw [List.map_append, List.sum_append]
    exact G.balanced_add B.balanced (G.balanced_add hLocal.1 hTerminal.1)
  let ports (L : ↥(kids)) : Finset (↥(L.1 : Set V) × ↥(L.1 : Set V)) :=
    Finset.univ.filter (fun uv => ∃ C ∈ M.localRows ++ M.terminalRows, ∃ e ∈ C.1.passages,
      G.quotientChild D W B ((N).head e.1) = some L ∧
        uv.1.1 = (uPort e.1).1 ∧ uv.2.1 = (vPort e.2).1)
  have hports (L : ↥(kids)) : (ports L).Nonempty := by
    obtain ⟨C, hC, e, he, hL⟩ := M.child_has_passage L
    obtain ⟨u, v, hu, hv, -, -⟩ := G.passage_charge_some D P W B entry exit
      (fun _ _ => 0) (fun _ _ => 0) e (C.1.passages_adjacent e he) L hL
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, e, he, hL, hu, hv⟩⟩
  have hkeep (L : ↥(kids)) (uv : ↥(L.1 : Set V) × ↥(L.1 : Set V)) (hmem : uv ∈ ports L) :
      (P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩ uv.1 uv.2).vertices ⊆
        (G.componentBackbone hF uv.1.1).vertices := by
    obtain ⟨-, C, hC, e, he, hL, hu, hv⟩ := Finset.mem_filter.mp hmem
    have hadj := C.1.passages_adjacent e he
    obtain ⟨u, v, hu', hv', hroute, -⟩ := G.passage_charge_some D P W B entry exit
      (fun _ _ => 0) (fun _ _ => 0) e hadj L hL
    have hu'' : uv.1 = u := Subtype.ext (hu.trans hu'.symm)
    have hv'' : uv.2 = v := Subtype.ext (hv.trans hv'.symm)
    have hsub : (P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩ uv.1 uv.2).vertices ⊆ C.2.circuit.2.vertices := by
      rw [hu'', hv'', ← hroute]
      exact C.2.passage e he hadj
    intro z hz
    have reach := G.circuit_reach (M.retained_counts_ge hC)
      (hsub (P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩ uv.1 uv.2).start_mem) (hsub hz)
    rcases (G.weakReach_component reach).cases_tail with hr' | ⟨u', -, a, ha, hv⟩
    · exact Or.inl hr'
    · exact Or.inr ⟨a, ha, hv.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
  have hchoose (L : ↥(kids)) := G.choose_region_child_seed D P (T L.1 L.2) p hp (B.arcs + M.retainedCounts)
    hF (ports L) (hports L) (hkeep L)
  choose coverage chosen hscore hbounds using hchoose
  let child (L : ↥(kids)) : G.LaminarRegion D := ⟨L.1, Or.inl (missed_child_data L.2).1⟩
  let s := (kids).attach.image child
  have hmem (i : G.LaminarRegion D) (hi : i ∈ s) : i.1 ∈ (kids) := by
    obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hi
    exact L.2
  have hsum (f : G.LaminarRegion D → ℝ) : (∑ i ∈ s, f i) = ∑ L : ↥(kids), f (child L) := by
    unfold s
    have hinj : Function.Injective child := fun L M h =>
      Subtype.ext (congrArg (fun i : G.LaminarRegion D => i.1) h)
    rw [Finset.sum_image (fun L _ M _ h => hinj h)]
    rfl
  let zeroPrice : ChildPrices := ⟨0, 0, 0, 0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num⟩
  let prices (i : G.LaminarRegion D) : ChildPrices :=
    if hi : i.1 ∈ (kids) then (T i.1 hi).childPrices (coverage ⟨i.1, hi⟩)
    else zeroPrice
  let seed (i : G.LaminarRegion D) : G.Backbone :=
    if hi : i.1 ∈ (kids) then (chosen ⟨i.1, hi⟩).seed else B
  let paid (i : G.LaminarRegion D) : A → ℕ :=
    if hi : i.1 ∈ (kids) then (chosen ⟨i.1, hi⟩).paid else 0
  let price (L : ↥(kids)) := (T L.1 L.2).childPrices (coverage L)
  let cap (L : Finset V) := if hi : L ∈ (kids) then (price ⟨L, hi⟩).diameter * min (price ⟨L, hi⟩).t 1 else 0
  let correction (i : G.LaminarRegion D) :=
    (prices i).diameter * (4 * max ((1 + p.lambda) * min (prices i).t 1 -
      p.inflation (prices i).f (prices i).z (prices i).u) 0)
  have hcap : G.PassageCaps D P W B entry exit hW r hr M cap := by
    intro C hC e he L hL u v hu hv
    have hm : (u, v) ∈ ports L := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, C, hC, e, he, hL, hu, hv⟩
    rw [show cap L.1 = (price L).diameter * min (price L).t 1 from dif_pos L.2]
    exact hbounds L (u, v) hm
  have hcL := G.restored_local_budget D P W B entry exit hW r hr M cap hcuts hcap
  have hcT := G.restored_terminal_budget D P W B entry exit hW r hr M cap hp rfl hcap
  let quotientCost := multisetCost (obj) (M.terminalRows.map (fun C => C.1.counts)).sum
  have hsumKids (f : Finset V → ℝ) : (∑ L ∈ (kids), f L) = ∑ L : ↥(kids), f L.1 :=
    (Finset.sum_attach _ _).symm
  have hd (L : ↥(kids)) : T.diameter L.1 = (price L).diameter := by
    simp [ChildTransports.diameter, price, ProperTransport.childPrices, L.2]
  have hinf (L : ↥(kids)) : T.inflation p L.1 = p.inflation (price L).f (price L).z (price L).u := by
    simp [ChildTransports.inflation, ProperTransport.inflation, price, ProperTransport.childPrices, L.2]
  have hf (L : ↥(kids)) : (price L).diameter * (price L).f = T.forwardValue L.1 := by
    rw [ChildTransports.forwardValue, dif_pos L.2]
    exact (T L.1 L.2).normalized_forward (coverage L)
  have hcap' (L : ↥(kids)) : cap L.1 = (price L).diameter * min (price L).t 1 := dif_pos L.2
  have hp' (L : ↥(kids)) : prices (child L) = price L := dif_pos L.2
  have hp'' (i : G.LaminarRegion D) (hi : i.1 ∈ (kids)) : prices i = price ⟨i.1, hi⟩ := dif_pos hi
  have hboundary (L : ↥(kids)) : (price L).boundary = 2 * D.weight L.1 := rfl
  let regions := P.regionData G D
  apply G.lifted_step_of_routed_outputs regions (D.arcCost G) p ⟨W, hW⟩ B s
    (prices := prices) (localArcs := localArcs) (terminalArcs := terminalArcs) (seed := seed) (paid := paid)
    (K := G.collapsedRegionNetwork D W B entry exit r) (H := M.quotientCounts) (π := G.restoredPort D W B)
    (quotientCost := quotientCost) (corrections := correction)
  · intro i hi
    exact Finset.card_lt_card (missed_child_data (hmem i hi)).2.1
  · intro i hi
    exact (missed_child_data (hmem i hi)).2.1.le
  · exact hLocal
  · exact hTerminal
  · intro i hi
    simp only [seed, dif_pos (hmem i hi)]
    exact (chosen ⟨i.1, hmem i hi⟩).meets
  · intro i hi
    simp only [paid, dif_pos (hmem i hi)]
    exact ⟨(chosen ⟨i.1, hmem i hi⟩).balanced, (chosen ⟨i.1, hmem i hi⟩).inside⟩
  · intro i hi e
    simp only [paid, seed, dif_pos (hmem i hi)]
    have h := (chosen ⟨i.1, hmem i hi⟩).contained e
    simpa [MergedRegionCircuits.retainedCounts, List.map_append, List.sum_append,
      localArcs, terminalArcs, Pi.add_apply, Nat.add_assoc] using h
  · intro i hi
    simp only [paid, seed, dif_pos (hmem i hi), hp'' i (hmem i hi)]
    exact hscore ⟨i.1, hmem i hi⟩
  · have he := D.volume_partition G W B
    change D.regionVolume G W = D.regionCoverage G W B + _
    rw [he, hsumKids, hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro L _
    rw [hp']
    rfl
  · intro i hi
    rw [hp'' i (hmem i hi)]
    rfl
  · intro i hi
    rw [hp'' i (hmem i hi)]
    exact (T i.1 (hmem i hi)).child_exterior _
  · intro u v he
    rcases G.restoredPort_fiber D W B u v he with h | h | ⟨L, hL, hu, hv⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨child ⟨L, hL⟩, Finset.mem_image.mpr ⟨⟨L, hL⟩, by simp, rfl⟩, hu, hv⟩)
  · intro e he
    obtain ⟨u, v, hu, hv, h⟩ := G.restored_label_connection D P W B entry exit hW r hr M e he
    exact ⟨u, v, hu, hv, by simpa [MergedRegionCircuits.retainedCounts, List.map_append,
      List.sum_append, localArcs, terminalArcs] using h⟩
  · exact G.restored_quotient_spans D P W B entry exit hW r hr M
  · apply hcL.trans_eq
    rw [hsumKids, hsum]
    apply Finset.sum_congr rfl
    intro L _
    rw [hp', hd, hcap', ← hboundary, mul_max_of_nonneg _ _ (price L).diameter_nonneg,
      mul_comm (price L).diameter p.θ]
  · apply M.terminalCost.trans_eq
    have he : (∑ L ∈ (kids),
        (2 * D.weight L + T.inflation p L * T.diameter L - p.lambda * T.forwardValue L)) =
        ∑ i ∈ s, ((prices i).boundary + (prices i).diameter *
          (p.inflation (prices i).f (prices i).z (prices i).u - p.lambda * (prices i).f)) := by
      rw [hsumKids, hsum]
      apply Finset.sum_congr rfl
      intro L _
      rw [hp', hd, hinf, ← hboundary, ← hf]
      ring
    rw [he]
    rfl
  · apply hcT.trans_eq
    unfold quotientCost
    congr 1
    rw [hsumKids, hsum]
    apply Finset.sum_congr rfl
    intro L _
    unfold correction
    rw [hp', hcap', hinf, hd]
    let x := (1 + p.lambda) * min (price L).t 1 - p.inflation (price L).f (price L).z (price L).u
    have heq : (1 + p.lambda) * ((price L).diameter * min (price L).t 1) -
        p.inflation (price L).f (price L).z (price L).u * (price L).diameter =
      (price L).diameter * x := by dsimp [x]; ring
    have hm := mul_max_of_nonneg x 0 (price L).diameter_nonneg
    rw [mul_zero] at hm
    rw [heq, ← hm]
    ring
  · intro i hi
    exact le_rfl

end
end ATSP.Network
