import ATSP.PathNormalization
import ATSP.PathDualAccounting
import ATSP.ComponentWalk

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] {G : Network V A}

omit [Fintype V] in
/-- Component ranks are monotone along every positive support arc. -/
theorem PathComponents.rank_mono {x : A → ℚ} {s t : V}
    (K : G.PathComponents x s t) (a : A) :
    (K.rank (G.tail a)).val ≤ (K.rank (G.head a)).val := by
  rcases K.adjacent a with h | h
  · exact (congrArg Fin.val h).symm.le
  · omega

omit [Fintype V] in
/-- An actual source-to-sink support walk visits every ordered component. -/
theorem PathComponents.walk_visits {x : A → ℚ} {s t : V}
    (K : G.PathComponents x s t) (P : G.Walk s t) (i : Fin K.count) :
    ∃ v ∈ P.vertices, K.rank v = i := by
  obtain ⟨C, hC⟩ := Walk.component_decomposition G P (rank := fun v => (K.rank v).val) (by
    intro a _
    rcases K.adjacent a with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr h)
  obtain ⟨v, hv, hi⟩ := C.visits_rank (i := i.val)
    (by rw [K.first]; exact Nat.zero_le _) (by have h := K.last; have hlt := i.isLt; omega)
  exact ⟨v, hC ▸ hv, Fin.ext hi⟩

variable {c : A → ℝ} {s t : V} (N : G.PathNormalizedData c s t)

/-- Positive dual sets are proper subsets of unique original support
components; this property is derived from the two paths and their cut budget. -/
theorem PathNormalizedData.positive_cut_unique_component (L : Finset V) (hL : L ∈ N.family) :
    ∃! i, L ⊂ N.components.part i := by
  apply G.positive_cut_unique_component N.components.rank N.components.part
    (fun i v => N.components.mem_part i v) (fun a => N.components.rank_mono a)
    N.P1 N.P2 L (N.laminar.1 L hL) ?_ (N.excludes_s L hL) (N.excludes_t L hL)
    (N.two_crossings L hL) (N.components.walk_visits N.P1) (N.components.walk_visits N.P2)
  intro u v hu hv
  obtain ⟨P, _⟩ := N.internalConnected L hL u v hu hv
  exact ⟨P⟩

/-- The exact containment premise needed when adjoining component regions
to the positively weighted laminar family in the fresh-vertex extension. -/
theorem PathNormalizedData.positive_cut_contained (L : Finset V) (hL : L ∈ N.family) :
    ∃ i, L ⊂ N.components.part i := (N.positive_cut_unique_component L hL).exists

/-- The original component masses sum to the original total dual mass. -/
theorem PathNormalizedData.component_mass_sum :
    (∑ i, ATSP.volume N.family (fun L => 2 * N.weight L) (N.components.part i)) = N.mass := by
  exact component_mass_partition N.family (fun L => 2 * N.weight L) N.components.part
    N.positive_cut_unique_component

omit [Fintype V] in
/-- The original two paths pay exactly for the positive dual sets they visit. -/
theorem PathNormalizedData.two_cost_eq_visited_mass :
    multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts =
      ∑ L ∈ N.family,
        if ((↑L : Set V) ∩ (N.P1.vertices ∪ N.P2.vertices)).Nonempty then 2 * N.weight L else 0 := by
  exact G.two_walk_cost_eq_visited_mass N.P1 N.P2 N.family N.weight N.arcCost (fun _ => rfl)
    N.excludes_s N.excludes_t N.two_crossings

omit [Fintype V] in
/-- Thus the induced two-path price lies in the interval used to normalize
it as a fraction of the total dual mass. -/
theorem PathNormalizedData.two_cost_bounds :
    0 ≤ multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts ∧
      multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts ≤ N.mass := by
  rw [N.two_cost_eq_visited_mass]
  exact visited_mass_bounds N.family N.weight (fun L hL => (N.positive L hL).le)
    (N.P1.vertices ∪ N.P2.vertices)

/-- Retaining both original visit sets gives the coverage needed by the
first initial-walk construction, summed over the original components. -/
theorem PathNormalizedData.two_cost_le_retained_coverage (R : G.Walk s t)
    (hretain : N.P1.vertices ∪ N.P2.vertices ⊆ R.vertices) :
    multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts ≤
      ∑ i, ∑ L ∈ ATSP.descendants N.family (N.components.part i),
        if ((↑L : Set V) ∩ R.vertices).Nonempty then 2 * N.weight L else 0 := by
  exact G.two_walk_cost_le_retained_coverage N.P1 N.P2 R N.family N.weight N.arcCost
    N.components.part (fun L hL => (N.positive L hL).le) (fun _ => rfl)
    N.excludes_s N.excludes_t N.two_crossings N.positive_cut_unique_component hretain

omit [Fintype V] in
/-- Nonnegative original costs bound the terminal potential gap using the
actual original support paths. -/
theorem PathNormalizedData.terminal_gap_le_two_cost :
    2 * (N.potential s - N.potential t) ≤
      multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts := by
  exact G.two_walk_potential_gap_le N.P1 N.P2 c N.arcCost N.potential
    N.cost_nonneg N.support_cost

omit [Fintype V] in
/-- The mass inequality before division, valid even when the dual mass is
zero. It is a consequence of the path LP identity and the two actual paths. -/
theorem PathNormalizedData.mass_lp_inequality :
    2 * N.mass ≤ 2 * G.pathLPValue c s t +
      (multisetCost N.arcCost N.P1.counts + multisetCost N.arcCost N.P2.counts) := by
  have h := N.terminal_gap_le_two_cost
  have hLP := N.lp_eq
  change G.pathLPValue c s t = N.mass - N.potential s + N.potential t at hLP
  linarith


omit [Fintype V] in
/-- The induced cut costs are nonnegative on every original support arc. -/
theorem PathNormalizedData.arcCost_nonneg (a : A) : 0 ≤ N.arcCost a := by
  unfold PathNormalizedData.arcCost
  apply Finset.sum_nonneg
  intro L hL
  split
  · exact (N.positive L hL).le
  · exact le_rfl

/-- Original proper-descendant endpoint charge in a component. Added own
component weights do not occur in this definition. -/
def PathNormalizedData.componentEndpointWeight (i : Fin N.components.count) (v : V) : ℝ :=
  ∑ L ∈ ATSP.descendants N.family (N.components.part i), if v ∈ L then N.weight L else 0

/-- Original endpoint charges are nonnegative. -/
theorem PathNormalizedData.componentEndpointWeight_nonneg (i : Fin N.components.count) (v : V) :
    0 ≤ N.componentEndpointWeight i v := by
  apply Finset.sum_nonneg
  intro L hL
  split
  · exact (N.positive L (Finset.mem_filter.mp hL).1).le
  · exact le_rfl

/-- Every original positive cut avoids the terminals, so both terminal
endpoint charges vanish in every component. -/
theorem PathNormalizedData.componentEndpointWeight_terminals (i : Fin N.components.count) :
    N.componentEndpointWeight i s = 0 ∧ N.componentEndpointWeight i t = 0 := by
  have hs : N.componentEndpointWeight i s = 0 := by
    apply Finset.sum_eq_zero
    intro L hL
    exact if_neg (N.excludes_s L (Finset.mem_filter.mp hL).1)
  have ht : N.componentEndpointWeight i t = 0 := by
    apply Finset.sum_eq_zero
    intro L hL
    exact if_neg (N.excludes_t L (Finset.mem_filter.mp hL).1)
  exact ⟨hs, ht⟩

/-- Any positive set containing a vertex belongs to that vertex's component. -/
theorem PathNormalizedData.containing_cut_in_component (v : V) (L : Finset V)
    (hL : L ∈ N.family) (hv : v ∈ L) : L ⊂ N.components.part (N.components.rank v) := by
  obtain ⟨i, hi⟩ := N.positive_cut_contained L hL
  have he : N.components.rank v = i := (N.components.mem_part i v).mp (hi.le hv)
  rw [he]
  exact hi

/-- At a vertex in its own component, every positive set containing it is
a proper descendant of that component. -/
theorem PathNormalizedData.componentEndpointWeight_eq_global (v : V) :
    N.componentEndpointWeight (N.components.rank v) v =
      ∑ L ∈ N.family, if v ∈ L then N.weight L else 0 := by
  unfold PathNormalizedData.componentEndpointWeight ATSP.descendants
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro L hL
  by_cases hv : v ∈ L
  · simp [hv, N.containing_cut_in_component v L hL hv]
  · simp [hv]

/-- An intercomponent arc pays precisely the two original endpoint charges.
No positive set can contain both endpoints because it lies in one component. -/
theorem PathNormalizedData.boundary_arc_cost (a : A)
    (hcross : N.components.rank (G.head a) ≠ N.components.rank (G.tail a)) :
    N.arcCost a =
      N.componentEndpointWeight (N.components.rank (G.tail a)) (G.tail a) +
        N.componentEndpointWeight (N.components.rank (G.head a)) (G.head a) := by
  rw [N.componentEndpointWeight_eq_global, N.componentEndpointWeight_eq_global,
    ← Finset.sum_add_distrib]
  unfold PathNormalizedData.arcCost
  apply Finset.sum_congr rfl
  intro L hL
  have hnotBoth : ¬ (G.tail a ∈ L ∧ G.head a ∈ L) := by
    rintro ⟨ht, hh⟩
    obtain ⟨i, hi⟩ := N.positive_cut_contained L hL
    have htail := (N.components.mem_part i (G.tail a)).mp (hi.le ht)
    have hhead := (N.components.mem_part i (G.head a)).mp (hi.le hh)
    exact hcross (hhead.trans htail.symm)
  by_cases ht : G.tail a ∈ L <;> by_cases hh : G.head a ∈ L
  · exact (hnotBoth ⟨ht, hh⟩).elim
  · simp [enters, ht, hh]
  · simp [enters, ht, hh]
  · simp [enters, ht, hh]

end
end ATSP.Network
