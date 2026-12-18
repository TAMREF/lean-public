import ATSP.LaminarTransport
import ATSP.Approximation

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

noncomputable section

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)

abbrev LaminarRegion := {W : Finset V // W ∈ D.family ∨ W = Finset.univ}

/-- The exterior term is the optimal canonical return cost less the
original endpoint payment. The full vertex set has no exterior. -/
def LaminarPaths.regionExterior (W : G.LaminarRegion D) : ℝ :=
  if W.1 ∈ D.family then
    let r := fun v => (D.exitMass G W.1 v : ℝ)
    let p := fun u => (D.entryMass G W.1 u : ℝ)
    let c (v u : ↥(W.1 : Set V)) := multisetCost (D.arcCost G) (P.path W v u).counts
    let h := fun v : ↥(W.1 : Set V) => D.endpointWeight G W.1 v.1
    sInf {value | ∃ Q : Coupling r p, transportCost Q.mass c - endpointValue r p h h = value}
  else 0

def LaminarPaths.regionData : G.Regions (G.LaminarRegion D) where
  verts W := ↑W.1
  depthMeasure W := W.1.card
  volume W := D.regionVolume G W.1
  exterior := P.regionExterior G D
  coverage W := D.regionCoverage G W.1

theorem LaminarPaths.regionExterior_top (W : G.LaminarRegion D) (hW : W.1 = Finset.univ) :
    P.regionExterior G D W = 0 := by
  have hn : W.1 ∉ D.family := fun hf => D.proper W.1 hf (by simp [hW])
  exact if_neg hn

/-- When a region has zero volume, all its paths, endpoint prices and
exterior costs vanish. The actual internal walks give the leaf step. -/
theorem LaminarPaths.zero_volume_lift (parameters : Parameters)
    (W : G.LaminarRegion D) (B : G.Backbone) (hzero : D.regionVolume G W.1 = 0)
    (hmeet : ((↑W.1 : Set V) ∩ B.vertices).Nonempty) :
    Nonempty (G.LiftedStep (P.regionData G D) (D.arcCost G) parameters W B) := by
  have hn := D.zero_volume_no_descendants G W.1 hzero
  have hcost (a : A) (ht : G.tail a ∈ W.1) (hh : G.head a ∈ W.1) : D.arcCost G a = 0 := by
    rw [D.internal_arc_cost G W.2 a ht hh, hn, Finset.sum_empty]
  have hcover : D.regionCoverage G W.1 B = 0 := by
    simp [StronglyLaminar.regionCoverage, hn]
  have hpath (u v : ↥(W.1 : Set V)) : multisetCost (D.arcCost G) (P.path W u v).counts = 0 := by
    rw [(P.path W u v).multisetCost_eq_arc_sum]
    have hz : (P.path W u v).arcs.map (D.arcCost G) = (P.path W u v).arcs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro a ha
      have hEnds := (P.path W u v).endpoints_mem ha
      exact hcost a (P.inside W u v hEnds.1) (P.inside W u v hEnds.2)
    rw [hz]
    simp
  have hh (v : V) : D.endpointWeight G W.1 v = 0 := by
    simp [StronglyLaminar.endpointWeight, hn]
  have he : P.regionExterior G D W = 0 := by
    by_cases hW : W.1 ∈ D.family
    · let r (v : ↥(W.1 : Set V)) := (D.exitMass G W.1 v : ℝ)
      let p (u : ↥(W.1 : Set V)) := (D.entryMass G W.1 u : ℝ)
      have hr : ∑ v, r v = 1 := by
        have he := congrArg (Rat.castHom ℝ) (D.exitMass_total G W.1 hW)
        rw [map_sum, map_one] at he
        exact he
      have hp : ∑ u, p u = 1 := by
        have he := congrArg (Rat.castHom ℝ) (D.entryMass_total G W.1 hW)
        rw [map_sum, map_one] at he
        exact he
      let Qr : Coupling r p :=
        { mass := fun v u => r v * p u
          nonneg := by
            intro v u
            apply mul_nonneg <;> apply Rat.cast_nonneg.mpr
            · exact Finset.sum_nonneg fun a _ => by
                split <;> first | exact (D.support a).le | exact le_rfl
            · exact Finset.sum_nonneg fun a _ => by
                split <;> first | exact (D.support a).le | exact le_rfl
          row := by intro v; rw [← Finset.mul_sum, hp, mul_one]
          col := by intro u; rw [← Finset.sum_mul, hr, one_mul] }
      unfold LaminarPaths.regionExterior
      rw [if_pos hW]
      have hs :
          {value | ∃ Q : Coupling (fun v => (D.exitMass G W.1 v : ℝ))
              (fun u => (D.entryMass G W.1 u : ℝ)),
              transportCost Q.mass (fun v u => multisetCost (D.arcCost G) (P.path W v u).counts) -
                endpointValue (fun v => (D.exitMass G W.1 v : ℝ)) (fun u => (D.entryMass G W.1 u : ℝ))
                  (fun v => D.endpointWeight G W.1 v.1) (fun u => D.endpointWeight G W.1 u.1) = value}
            = ({0} : Set ℝ) := by
        ext r
        simp only [Set.mem_setOf_eq, hpath, hh, transportCost, endpointValue, mul_zero,
          Finset.sum_const_zero, add_zero, sub_zero, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, hr⟩ => hr.symm, fun hr => ⟨Qr, hr.symm⟩⟩
      dsimp only
      rw [hs, csInf_singleton]
    · exact if_neg hW
  obtain ⟨r, hrW, hrB⟩ := hmeet
  apply G.zero_volume_step (P.regionData G D) (D.arcCost G) parameters W B W.1 rfl hzero he hcover
    hcost hrB
  intro v hv
  exact ⟨P.path W ⟨r, hrW⟩ ⟨v, hv⟩, P.path W ⟨v, hv⟩ ⟨r, hrW⟩, P.inside .., P.inside ..⟩

/-- Apply the recursive invariant with the manuscript's split on region
volume. The zero-volume construction is already proved. -/
theorem LaminarPaths.recursive_augmentation (parameters : Parameters) (hp : parameters.Valid)
    (positiveStep : ∀ (W : G.LaminarRegion D) (B : G.Backbone),
      0 < D.regionVolume G W.1 → ((↑W.1 : Set V) ∩ B.vertices).Nonempty →
      Nonempty (G.LiftedStep (P.regionData G D) (D.arcCost G) parameters W B))
    (W : G.LaminarRegion D) (B : G.Backbone) (hmeet : ((↑W.1 : Set V) ∩ B.vertices).Nonempty) :
    ∃ F, G.Augments (↑W.1 : Set V) B F ∧ multisetCost (D.arcCost G) F ≤
      augmentationBudget parameters (D.regionVolume G W.1) (P.regionExterior G D W)
        (D.regionCoverage G W.1 B) := by
  refine G.recursive_augmentation (P.regionData G D) (D.arcCost G) parameters hp ?_ W B hmeet
  intro U C hC
  rcases (D.volume_nonneg G U.1).eq_or_lt with hzero | hpos
  · exact P.zero_volume_lift G D parameters U C hzero.symm hC
  · exact positiveStep U C hpos hC

/-- The top region has the actual maximum-diameter seed of the manuscript. -/
theorem LaminarPaths.top_region [Nonempty V] :
    Nonempty (G.TopRegion (P.regionData G D) (D.arcCost G)) := by
  let W : G.LaminarRegion D := ⟨Finset.univ, Or.inr rfl⟩
  obtain ⟨d, B, -, -, hd, -, -, hc, hcov⟩ :=
    P.diameter_seed G D W Finset.univ_nonempty
  exact ⟨⟨W, by simp [LaminarPaths.regionData, W], P.regionExterior_top G D W rfl,
    D.volume_nonneg G _, B, d, hd, hc, hcov⟩⟩

/-- The transport choice is an actual connected Eulerian seed consisting
of a canonical path and its return. Averaging selects a positive-mass
pair with the stated seed score. -/
theorem LaminarPaths.transport_seed
    (W : G.LaminarRegion D) (q : ℝ) (hq : 1 ≤ q)
    (forward : Coupling (fun u => (D.entryMass G W.1 u : ℝ)) (fun v => (D.exitMass G W.1 v : ℝ)))
    (reverse : Coupling (fun v => (D.exitMass G W.1 v : ℝ)) (fun u => (D.entryMass G W.1 u : ℝ)))
    (hW : W.1 ∈ D.family)
    (hopt : ∀ Q : Coupling (fun v => (D.exitMass G W.1 v : ℝ)) (fun u => (D.entryMass G W.1 u : ℝ)),
      transportCost reverse.mass (fun v u => multisetCost (D.arcCost G) (P.path W v u).counts) ≤
      transportCost Q.mass (fun v u => multisetCost (D.arcCost G) (P.path W v u).counts)) :
    let c (u v : ↥(W.1 : Set V)) := multisetCost (D.arcCost G) (P.path W u v).counts
    let h (u : ↥(W.1 : Set V)) := D.endpointWeight G W.1 u.1
    ∃ B : G.Backbone, B.root ∈ W.1 ∧ G.inside B.arcs (↑W.1 : Set V) ∧
      multisetCost (D.arcCost G) B.arcs - q * D.regionCoverage G W.1 B ≤
      transportCost forward.mass c - (q - 1) * transportCost reverse.mass c -
        q * endpointValue (fun u => (D.entryMass G W.1 u : ℝ)) (fun v => (D.exitMass G W.1 v : ℝ)) h h := by
  let T := ↥(W.1 : Set V)
  let c (u v : T) := multisetCost (D.arcCost G) (P.path W u v).counts
  let h (u : T) := D.endpointWeight G W.1 u.1
  let walk (u v : T) := (P.path W u v).append (P.path W v u)
  let seed (u v : T) := G.componentBackbone (walk u v).balanced u.1
  let score (u v : T) := multisetCost (D.arcCost G) (seed u v).arcs - q * D.regionCoverage G W.1 (seed u v)
  have hseed (u v : T) (a : A) : (seed u v).arcs a ≤ (walk u v).counts a :=
    G.componentArcs_le _ _ _
  have hcost (u v : T) : multisetCost (D.arcCost G) (seed u v).arcs ≤ c u v + c v u := by
    have hs : multisetCost (D.arcCost G) (seed u v).arcs ≤ multisetCost (D.arcCost G) (walk u v).counts := by
      apply Finset.sum_le_sum
      intro a _
      have hcast : (↑((seed u v).arcs a) : ℝ) ≤ ↑((walk u v).counts a) := by
        exact_mod_cast hseed u v a
      exact mul_le_mul_of_nonneg_left hcast (D.arcCost_nonneg G a)
    apply hs.trans_eq
    change multisetCost (D.arcCost G) ((P.path W u v).append (P.path W v u)).counts = _
    rw [Walk.counts_append, multisetCost_add]
  have hcov (u v : T) : P.augmentedCost G D W v u ≤ D.regionCoverage G W.1 (seed u v) := by
    unfold LaminarPaths.augmentedCost
    rw [P.coverage_identity G D W v u]
    unfold StronglyLaminar.regionCoverage
    have hsub : (P.path W v u).vertices ⊆ (seed u v).vertices := by
      apply Set.Subset.trans _ ((walk u v).subset_component (walk u v).balanced (fun _ => le_rfl))
      intro w hw
      exact (Walk.vertices_append ..).symm ▸ Or.inr hw
    apply Finset.sum_le_sum
    intro L hL
    by_cases hP : ((↑L : Set V) ∩ (P.path W v u).vertices).Nonempty
    · obtain ⟨w, hw, hp⟩ := hP
      have hb : ((↑L : Set V) ∩ (seed u v).vertices).Nonempty := ⟨w, hw, hsub hp⟩
      simp [hb, show ((↑L : Set V) ∩ (P.path W v u).vertices).Nonempty from ⟨w, hw, hp⟩]
    · rw [if_neg hP]
      split
      · exact mul_nonneg (by norm_num) (D.positive L (Finset.mem_filter.mp hL).1).le
      · exact le_rfl
  have hscore (u v : T) : score u v ≤ c u v - (q - 1) * c v u - q * (h u + h v) := by
    have hs := mul_le_mul_of_nonneg_left (hcov u v) (by linarith)
    unfold LaminarPaths.augmentedCost at hs
    dsimp [score, c, h] at hs ⊢
    linarith [hcost u v]
  have hm : ∑ u : T, (D.entryMass G W.1 u : ℝ) = 1 := by
    have he := congrArg (Rat.castHom ℝ) (D.entryMass_total G W.1 hW)
    rw [map_sum, map_one] at he
    exact he
  let transposed : Coupling (fun v => (D.exitMass G W.1 v : ℝ))
      (fun u => (D.entryMass G W.1 u : ℝ)) := {
    mass := fun v u => forward.mass u v
    nonneg := fun v u => forward.nonneg u v
    row := forward.col
    col := forward.row }
  have hT : transportCost reverse.mass c ≤ transportCost forward.mass (fun u v => c v u) :=
    (hopt transposed).trans_eq (forward.transpose_value c)
  obtain ⟨u, v, -, hs⟩ := transport_backbone_score forward hq hm rfl hT hscore
  refine ⟨seed u v, u.2, ?_, hs⟩
  intro a ha
  have hp := (walk u v).endpoints_mem (((walk u v).counts_pos a).mp (ha.trans_le (hseed u v a)))
  have hinside : (walk u v).vertices ⊆ (↑W.1 : Set V) := by
    unfold walk
    rw [Walk.vertices_append]
    exact Set.union_subset (P.inside W u v) (P.inside W v u)
  exact ⟨hinside hp.1, hinside hp.2⟩


end
end ATSP.Network
