import ATSP.FlowExchange

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type*} [Fintype V] [Fintype A] (G : Network V A)

/-- Comparing two nested shores using the part of the outer shore that
can feed the inner one. All internal entries to the inner shore come
from the feeder, which itself is fed only from outside the outer shore. -/
theorem cut_le_of_feeder {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {S T Y : Set V} (hST : S ⊆ T) (hYT : Y ⊆ T) (hSY : Disjoint S Y)
    (hflow : ∀ v ∈ Y, G.outdegree p v ≤ G.indegree p v)
    (hfeed : ∀ a, 0 < p a → G.tail a ∈ T → G.enters S a → G.tail a ∈ Y)
    (hentry : ∀ a, 0 < p a → G.enters Y a → G.tail a ∉ T) :
    G.incoming p S ≤ G.incoming p T := by
  let direct : A → ℝ := fun a => if G.tail a ∉ T ∧ G.head a ∈ S then p a else 0
  let inside : A → ℝ := fun a => if G.tail a ∈ T ∧ G.enters S a then p a else 0
  have hsum : G.incoming p S = (∑ a, direct a) + ∑ a, inside a := by
    unfold incoming
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ht : G.tail a ∈ T <;> by_cases hs : G.tail a ∈ S <;>
      by_cases hh : G.head a ∈ S
    all_goals first | exact False.elim (ht (hST hs)) | simp [direct, inside, enters, ht, hs, hh]
  have hinside : (∑ a, inside a) ≤ G.incoming p Yᶜ := by
    unfold incoming
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h : G.tail a ∈ T ∧ G.enters S a
    · by_cases ha : 0 < p a
      · have ht := hfeed a ha h.1 h.2
        have hh : G.head a ∉ Y := fun hv => Set.disjoint_left.mp hSY h.2.2 hv
        simp [inside, h, enters, ht, hh, h.2.1, h.2.2]
      · have hz := le_antisymm (le_of_not_gt ha) (hp a)
        simp [inside, hz]
    · simp only [inside, if_neg h]
      split <;> simp [hp a]
  have hbudget : (∑ a, direct a) + G.incoming p Y ≤ G.incoming p T := by
    unfold incoming
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hp' : 0 < p a
    · by_cases hd : G.tail a ∉ T ∧ G.head a ∈ S
      · have hy : ¬ G.enters Y a :=
          fun h => Set.disjoint_left.mp hSY hd.2 h.2
        have ht : G.enters T a := ⟨hd.1, hST hd.2⟩
        simp [direct, hd, hy, ht]
      · by_cases hy : G.enters Y a
        · have ht : G.enters T a := ⟨hentry a hp' hy, hYT hy.2⟩
          simp [direct, hd, hy, ht]
        · simp only [direct, if_neg hd, if_neg hy, zero_add]
          split <;> simp [hp a]
    · have hz := le_antisymm (le_of_not_gt hp') (hp a)
      simp [direct, hz]
  rw [hsum]
  exact (add_le_add (le_refl _) (hinside.trans (G.outgoing_le_incoming Y hflow))).trans hbudget

/-- A flow without internal sources enters an inner shore no more often
than the enclosing shore if it has no excursion from the inner shore back
to itself. The feeder consists of all outside ancestors of the inner shore. -/
theorem cut_le_of_no_excursion {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {S T : Set V} (hST : S ⊆ T)
    (hflow : ∀ v ∈ T, G.outdegree p v ≤ G.indegree p v)
    (hreturn : ∀ a, 0 < p a → G.tail a ∈ S → G.head a ∈ T → G.head a ∉ S →
      ∀ v ∈ S, ¬ G.directedReach (G.internalSupport p T) (G.head a) v) :
    G.incoming p S ≤ G.incoming p T := by
  let Y := {u ∈ T | u ∉ S ∧ ∃ v ∈ S, G.directedReach (G.internalSupport p T) u v}
  have hYT : Y ⊆ T := fun _ h => h.1
  have hSY : Disjoint S Y := Set.disjoint_left.mpr fun _ hs hy => hy.2.1 hs
  apply G.cut_le_of_feeder hp hST hYT hSY (fun v hv => hflow v (hYT hv))
  · intro a ha ht he
    have hstep : G.directedReach (G.internalSupport p T) (G.tail a) (G.head a) :=
      Relation.ReflTransGen.single
        ⟨a, G.internalSupport_pos.2 ⟨ha, ht, hST he.2⟩, rfl, rfl⟩
    exact ⟨ht, he.1, G.head a, he.2, hstep⟩
  · intro a ha he ht
    have hs := he.2
    obtain ⟨hhead, hnot, v, hv, hreach⟩ := hs
    by_cases hu : G.tail a ∈ S
    · exact hreturn a ha hu hhead hnot v hv hreach
    · have hstep : G.directedReach (G.internalSupport p T) (G.tail a) (G.head a) :=
        Relation.ReflTransGen.single ⟨a, G.internalSupport_pos.2 ⟨ha, ht, hhead⟩, rfl, rfl⟩
      exact he.1 ⟨ht, hu, v, hv, hstep.trans hreach⟩

/-- A vertex with more incoming flow than the entire enclosing shore
lies on a positive cycle inside that shore. This avoids assuming a flow
decomposition when testing a saturated cap. -/
theorem internal_cycle_of_excess_indegree {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {T : Set V} {v : V} (hv : v ∈ T)
    (hflow : ∀ w ∈ T, G.outdegree p w ≤ G.indegree p w)
    (hexcess : G.incoming p T < G.indegree p v) :
    ∃ a, G.tail a = v ∧ 0 < p a ∧ G.head a ∈ T ∧
      G.directedReach (G.internalSupport p T) (G.head a) v := by
  by_contra hn
  have hloop (a : A) (ht : G.tail a = v) (hh : G.head a = v) : p a = 0 := by
    by_contra hz
    have hpos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hz)
    exact hn ⟨a, ht, hpos, hh ▸ hv, hh ▸ Relation.ReflTransGen.refl⟩
  have hsingleton : G.incoming p ({v} : Set V) = G.indegree p v := by
    unfold incoming indegree
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hh : G.head a = v
    · by_cases ht : G.tail a = v
      · simp [enters, hh, ht, hloop a ht hh]
      · simp [enters, hh, ht]
    · simp [enters, hh]
  have hle := G.cut_le_of_no_excursion hp (Set.singleton_subset_iff.mpr hv) hflow
    (fun a ha ht hh _ w hw hreach =>
      hn ⟨a, ht, ha, hh, (show w = v from hw) ▸ hreach⟩)
  exact (not_lt_of_ge (hsingleton ▸ hle)) hexcess

/-- The connector cut of a pair without an excursion is at least the
original incoming cut of its inner shore. -/
theorem connector_cut_lower_bound {p k : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {S T : Set V} (hST : S ⊆ T)
    (hflow : ∀ v ∈ T, G.outdegree p v ≤ G.indegree p v)
    (hreturn : ∀ a, 0 < p a → G.tail a ∈ S → G.head a ∈ T → G.head a ∉ S →
      ∀ v ∈ S, ¬ G.directedReach (G.internalSupport p T) (G.head a) v) :
    G.incoming (fun a => p a + k a) S ≤ G.connectorCut p k S T := by
  have h := G.cut_le_of_no_excursion hp hST hflow hreturn
  have hadd : G.incoming (fun a => p a + k a) S = G.incoming p S + G.incoming k S := by
    simpa only [one_mul] using G.incoming_affine p k 1 S
  rw [hadd, connectorCut]
  linarith

end ATSP.Network
