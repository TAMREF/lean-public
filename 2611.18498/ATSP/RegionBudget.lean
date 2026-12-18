import ATSP.RegionConnectivity
import ATSP.RegionSeeds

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
local notation "π" => missedPort D.family W (Backbone.vertexFinset G B) D.laminar
local notation "Kq" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "N" => pairedExterior (Kq) ((π) ∘ entry) ((π) ∘ exit) (id : J → J)
local notation "Pa" => (G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool))
local notation "Row" => RestoredRegionCircuit G D P W B entry exit hW

private theorem sum_child_vertex_prices (c : ↥(kids) → ℝ) :
    (∑ q : Qv ⊕ J, (G.quotientChild D W B q).elim 0 c) = ∑ L : ↥(kids), c L := by
  let q (L : ↥(kids)) : Qv ⊕ J := .inl (Classical.choose (missed_child_image_singleton D.laminar L.2))
  have hq (L : ↥(kids)) : G.quotientChild D W B (q L) = some L :=
    G.quotientChild_of_image D W B L _ (Classical.choose_spec (missed_child_image_singleton D.laminar L.2))
  have hinj : Function.Injective q := fun L M h => Option.some.inj ((hq L).symm.trans
    ((congrArg (G.quotientChild D W B) h).trans (hq M)))
  let f (v : Qv ⊕ J) := (G.quotientChild D W B v).elim 0 c
  have hsupport : ∀ v ∈ (Finset.univ : Finset (Qv ⊕ J)), v ∉ Finset.univ.image q → f v = 0 := by
    intro v _ hv
    cases he : G.quotientChild D W B v with
    | none => simp [f, he]
    | some L =>
      obtain ⟨u, hu, hL⟩ := G.quotientChild_image D W B he
      have heq := (Classical.choose_spec (missed_child_image_singleton D.laminar L.2)).symm.trans hL
      have h' : q L = v := (congrArg Sum.inl (Set.singleton_injective heq)).trans hu.symm
      exact (hv (Finset.mem_image.mpr ⟨L, Finset.mem_univ _, h'⟩)).elim
  change (∑ v, f v) = _
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupport, Finset.sum_image (fun u _ v _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro L _
  simp [f, hq]

private theorem list_cost_sum {X E : Type} [Fintype E] (rows : List X) (x : X → E → ℕ) (c : E → ℝ) :
    multisetCost c (rows.map x).sum = (rows.map (fun C => multisetCost c (x C))).sum := by
  induction rows with
  | nil => simp [multisetCost, cost]
  | cons C rows ih => simp [multisetCost_add, ih]

variable {T : G.ChildTransports D P W B} {p : Parameters} {obj : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool) → ℝ}
variable {rank : MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar → ℕ} {comparison : ℝ}
variable (M : G.MergedRegionCircuits D P W B entry exit hW r hr T p.θ obj rank p.α comparison)

variable (cap : Finset V → ℝ)

local notation "uPort" => (pairedTarget (quotientTarget G D W B) entry)
local notation "vPort" => (pairedSource (quotientSource G D W B) entry exit)

def PassageCaps : Prop :=
  ∀ C ∈ M.localRows ++ M.terminalRows, ∀ e ∈ C.1.passages,
    ∀ L : ↥(kids), G.quotientChild D W B ((N).head e.1) = some L →
      ∀ u v : ↥(L.1 : Set V), u.1 = (uPort e.1).1 → v.1 = (vPort e.2).1 →
        P.augmentedCost G D ⟨L.1, Or.inl (missed_child_data L.2).1⟩ u v ≤ cap L.1

/-- Pay the actual lifted local circuits with the envelope determined by
the largest retained canonical passage of each child. -/
theorem restored_local_budget (hcuts : G.RespectsSurvivingCuts D W B rank)
    (hcap : G.PassageCaps D P W B entry exit hW r hr M cap) :
    multisetCost (D.arcCost G) (M.localRows.map (fun C => C.2.circuit.counts)).sum ≤
      ∑ L ∈ (kids), p.α * (2 * D.weight L + max (p.θ * T.diameter L) (cap L)) := by
  let fee := G.localFee D
  let bound (L : ↥(kids)) := 2 * D.weight L.1 + max (p.θ * (T L.1 L.2).diameter) (cap L.1)
  let env (q : Qv ⊕ J) := (G.quotientChild D W B q).elim 0 bound
  have hbase (v : Qv ⊕ J) : G.childBaseline D P W B T p.θ v ≤ env v := by
    unfold childBaseline env
    cases G.quotientChild D W B v with
    | none => exact le_rfl
    | some L =>
      change 2 * D.weight L.1 + p.θ * (T L.1 L.2).diameter ≤
        2 * D.weight L.1 + max (p.θ * (T L.1 L.2).diameter) (cap L.1)
      exact add_le_add_right (le_max_left ..) _
  have hpoint (C : Row) (hC : C ∈ M.localRows) (e : Pa × Pa) (he : e ∈ C.1.passages) :
      G.childPassageCharge D P W B entry exit fee fee e ≤ G.restoredPassagePrice D P W B entry exit r T p.θ e ∧
        G.restoredPassagePrice D P W B entry exit r T p.θ e ≤ env ((N).head e.1) := by
    have hadj := C.1.passages_adjacent e he
    cases hc : G.quotientChild D W B ((N).head e.1) with
    | none =>
      rw [G.passage_charge_none D P W B entry exit fee fee e hadj hc,
        G.restoredPassagePrice_none D P W B entry exit r T p.θ e hc]
      simp [env, hc]
    | some L =>
      obtain ⟨u, v, hu, hv, -, hcst⟩ := G.passage_charge_some D P W B entry exit fee fee e hadj L hc
      have hb := hcap C (List.mem_append_left _ hC) e he L hc u v hu hv
      rw [G.restoredPassagePrice_some D P W B entry exit r T p.θ e hadj L hc u v hu hv, hcst]
      constructor
      · unfold LaminarPaths.augmentedCost
        dsimp [fee, localFee]
        linarith [le_max_right (p.θ * (T L.1 L.2).diameter)
          (D.endpointWeight G L.1 u.1 + multisetCost (D.arcCost G)
            (P.path ⟨L.1, Or.inl (missed_child_data L.2).1⟩ u v).counts + D.endpointWeight G L.1 v.1)]
      · simp only [env, hc, Option.elim_some, bound]
        exact add_le_add_right (max_le_max_left _ hb) _
  have hM := M.localCost env hbase (fun C hC e he => (hpoint C hC e he).2)
  have he : (∑ q, env q) = ∑ L ∈ (kids), (2 * D.weight L + max (p.θ * T.diameter L) (cap L)) := by
    unfold env
    rw [G.sum_child_vertex_prices D W B bound]
    let f (L : Finset V) := 2 * D.weight L + max (p.θ * T.diameter L) (cap L)
    calc
      _ = ∑ L : ↥(kids), f L.1 := by
        apply Finset.sum_congr rfl
        intro L _
        simp [bound, f, ChildTransports.diameter, L.2]
      _ = _ := Finset.sum_attach (kids) f

  rw [he, Finset.mul_sum] at hM
  rw [list_cost_sum]
  apply le_trans (List.sum_le_sum (fun C hC => ?_)) hM
  rw [G.local_circuit_price D P W B entry exit hW C.1 C.2 rank hcuts (M.localOutside C hC) (M.localNeutral C hC)]
  exact List.sum_le_sum (fun e he => (hpoint C hC e he).1)

private theorem sum_list_finset {X I R : Type} [AddCommMonoid R] (rows : List X) (s : Finset I)
    (f : X → I → R) :
    (rows.map (fun C => ∑ i ∈ s, f C i)).sum = ∑ i ∈ s, (rows.map (fun C => f C i)).sum := by
  induction rows with
  | nil => simp
  | cons C rows ih => simp [ih, Finset.sum_add_distrib]

private theorem sum_indegree_list {Q E X : Type} [Fintype E] (K : Network Q E)
    (rows : List X) (cnt : X → E → ℕ) (v : Q) :
    (rows.map (fun C => K.indegree (cnt C) v)).sum = K.indegree (rows.map cnt).sum v := by
  induction rows with
  | nil => simp [indegree]
  | cons C rows ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold indegree
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp_all

set_option maxHeartbeats 500000 in
/-- Terminal corrections are charged only at the preserved passage
occurrences. There are at most four occurrences at any missed child. -/
theorem restored_terminal_budget (hp : p.Valid)
    (hobj : obj = G.privateAdjustedObjective D W B entry exit p.lambda (T.inflation p)
      T.diameter T.a T.b (G.returnResidual D P W entry exit hW))
    (hcap : G.PassageCaps D P W B entry exit hW r hr M cap) :
    multisetCost (D.arcCost G) (M.terminalRows.map (fun C => C.2.circuit.counts)).sum ≤
      multisetCost obj (M.terminalRows.map (fun C => C.1.counts)).sum +
        ∑ L ∈ (kids), 4 * max ((1 + p.lambda) * cap L - T.inflation p L * T.diameter L) 0 := by
  let τ := T.inflation p
  let d := T.diameter
  let f := G.correctionFee D p.lambda τ d T.a
  let g := G.correctionFee D p.lambda τ d T.b
  let charge := G.childPassageCharge D P W B entry exit f g
  let bound (L : Finset V) := max ((1 + p.lambda) * cap L - τ L * d L) 0
  let pay (e : Pa × Pa) (L : Finset V) :=
    if (N).head e.1 ∈ G.survivingShore D W B L then bound L else 0
  have hpoint (C : Row) (hC : C ∈ M.terminalRows) (e : Pa × Pa) (he : e ∈ C.1.passages) :
      charge e ≤ ∑ L ∈ (kids), pay e L := by
    have hadj := C.1.passages_adjacent e he
    cases hc : G.quotientChild D W B ((N).head e.1) with
    | none =>
      change G.childPassageCharge D P W B entry exit f g e ≤ _
      rw [G.passage_charge_none D P W B entry exit f g e hadj hc]
      exact Finset.sum_nonneg (fun L _ => by
        unfold pay
        split
        · exact le_max_right ..
        · exact le_rfl)
    | some L =>
      obtain ⟨u, v, hu, hv, -, hcst⟩ := G.passage_charge_some D P W B entry exit f g e hadj L hc
      have hb := hcap C (List.mem_append_right _ hC) e he L hc u v hu hv
      have hd := (T L.1 L.2).dualFeasible u v
      have hsa : T.a L.1 u.1 = (T L.1 L.2).a u := by simp [ChildTransports.a, L.2]
      have hsb : T.b L.1 v.1 = (T L.1 L.2).b v := by simp [ChildTransports.b, L.2]
      have hd' := mul_le_mul_of_nonneg_left hd hp.lambda_pos.le
      have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 + p.lambda by linarith [hp.lambda_pos])
      have hfee : charge e ≤ (1 + p.lambda) * cap L.1 - τ L.1 * d L.1 := by
        dsimp only [charge]
        rw [hcst]
        unfold f g correctionFee
        rw [hsa, hsb]
        unfold LaminarPaths.augmentedCost at hb'
        have hx := D.endpointWeight_nonneg G L.1 u.1
        have hy := D.endpointWeight_nonneg G L.1 v.1
        nlinarith [mul_nonneg hp.lambda_pos.le hx, mul_nonneg hp.lambda_pos.le hy]
      apply hfee.trans ((le_max_left _ 0).trans ?_)
      have hs : pay e L.1 = bound L.1 := if_pos ((G.childShore_lookup D W B L.2 _).mpr hc)
      change bound L.1 ≤ _
      rw [← hs]
      exact Finset.single_le_sum (f := pay e) (fun M _ => by
        unfold pay
        split
        · exact le_max_right ..
        · exact le_rfl) L.2
  have hcap_sum (L : Finset V) (hL : L ∈ (kids)) :
      (M.terminalRows.map (fun C => (C.1.passages.map (fun e => pay e L)).sum)).sum ≤ 4 * bound L := by
    obtain ⟨q, hq⟩ := missed_child_image_singleton D.laminar hL
    have hs : G.survivingShore (J := J) D W B L = {Sum.inl q} := by simp [survivingShore, hq]
    have hterm := M.terminalDegree (.inl q) ⟨q, ⟨L, hL, hq⟩, rfl⟩
    let z : Qv ⊕ J := .inl q
    have hcount (C : Row) : (C.1.passages.map (fun e => pay e L)).sum =
        ((N).indegree (R := ℕ) C.1.counts z : ℝ) * bound L := by
      let hit (e : Pa × Pa) : ℕ := if (N).head e.1 = z then 1 else 0
      have hm : ∀ e : Pa × Pa, pay e L = (hit e : ℝ) * bound L := by
        intro e
        unfold pay hit
        rw [hs]
        by_cases he : (N).head e.1 = z <;> simp [z, he]
      simp only [hm]
      rw [List.sum_map_mul_right]
      have hn : (C.1.passages.map hit).sum = (N).indegree C.1.counts z := by
        convert C.1.passage_indegree z using 2
        apply List.map_congr_left
        intro e _
        by_cases he : (N).head e.1 = z
        · simp only [hit, if_pos he]
        · simp only [hit, if_neg he]
      have he := congrArg (fun n : ℕ => (n : ℝ)) hn
      rw [Nat.cast_list_sum, List.map_map] at he
      exact congrArg (fun x : ℝ => x * bound L) he
    simp_rw [hcount]
    rw [List.sum_map_mul_right]
    have hsum := congrArg (fun n : ℕ => (n : ℝ))
      (sum_indegree_list (N) M.terminalRows (fun C => C.1.counts) z)
    rw [Nat.cast_list_sum, List.map_map] at hsum
    exact (congrArg (fun x : ℝ => x * bound L) hsum).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hterm) (le_max_right ..))
  have htermPrice (C : Row) := G.terminal_circuit_price D P W B entry exit hW C.1 C.2
    p.lambda τ d T.a T.b
  rw [list_cost_sum, list_cost_sum]
  have hrewrite : (M.terminalRows.map (fun C => multisetCost (D.arcCost G) C.2.circuit.counts)).sum =
      (M.terminalRows.map (fun C => multisetCost obj C.1.counts +
        (C.1.passages.map charge).sum)).sum := by
    congr 1
    apply List.map_congr_left
    intro C _
    rw [hobj]
    exact htermPrice C
  rw [hrewrite, List.sum_map_add]
  apply add_le_add_right
  apply le_trans (List.sum_le_sum (fun C hC => List.sum_le_sum (fun e he => hpoint C hC e he)))
  simp_rw [sum_list_finset]
  exact Finset.sum_le_sum hcap_sum

end
end ATSP.Network
