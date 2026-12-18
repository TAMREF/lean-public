import ATSP.LaminarPaths
import ATSP.PathCompletion

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} (G : Network V A)

/-- Entering and leaving counts differ only by the endpoint memberships. -/
theorem Walk.path_crossing_balance {u v : V} (P : G.Walk u v) (S : Set V) :
    P.crossings G S + (if u ∈ S then 1 else 0) =
      P.crossings G Sᶜ + (if v ∈ S then 1 else 0) := by
  induction P with
  | nil => simp [Walk.crossings, Walk.arcs]
  | cons a P ih =>
    have he (T : Set V) : (Walk.cons a P).crossings G T =
        (if G.enters T a then 1 else 0) + P.crossings G T := rfl
    rw [he, he]
    by_cases ht : G.tail a ∈ S <;> by_cases hh : G.head a ∈ S <;>
      simp [enters, ht, hh] at ih ⊢ <;> omega

/-- With both endpoints outside the cut, a two-crossing budget for two
walks forbids both from visiting it and pays exactly for their union's visit. -/
theorem two_walk_cut_charge {s t : V} (P Q : G.Walk s t) (S : Set V)
    (hs : s ∉ S) (ht : t ∉ S)
    (hbudget : P.crossings G S + P.crossings G Sᶜ +
      Q.crossings G S + Q.crossings G Sᶜ ≤ 2) :
    ¬ ((S ∩ P.vertices).Nonempty ∧ (S ∩ Q.vertices).Nonempty) ∧
      P.crossings G S + P.crossings G Sᶜ + Q.crossings G S + Q.crossings G Sᶜ =
        if (S ∩ (P.vertices ∪ Q.vertices)).Nonempty then 2 else 0 := by
  have hp := Walk.path_crossing_balance G P S
  have hq := Walk.path_crossing_balance G Q S
  simp only [if_neg hs, if_neg ht, add_zero] at hp hq
  have hP := G.canonical_cut_charge P S (fun h => (hs h).elim) (by omega) (by omega)
  have hQ := G.canonical_cut_charge Q S (fun h => (hs h).elim) (by omega) (by omega)
  simp only [if_neg hs, if_neg ht, add_zero] at hP hQ
  have hunion : (S ∩ (P.vertices ∪ Q.vertices)).Nonempty ↔
      (S ∩ P.vertices).Nonempty ∨ (S ∩ Q.vertices).Nonempty := by
    constructor
    · rintro ⟨v, hv, hP | hQ⟩
      · exact Or.inl ⟨v, hv, hP⟩
      · exact Or.inr ⟨v, hv, hQ⟩
    · rintro (⟨v, hv, hP⟩ | ⟨v, hv, hQ⟩)
      · exact ⟨v, hv, Or.inl hP⟩
      · exact ⟨v, hv, Or.inr hQ⟩
  by_cases hPvis : (S ∩ P.vertices).Nonempty <;>
    by_cases hQvis : (S ∩ Q.vertices).Nonempty <;>
    simp only [hPvis, hQvis, if_true, if_false] at hP hQ <;>
    simp [hPvis, hQvis, hunion] <;> omega

/-- The induced cost of a cut equals its crossing count times its weight. -/
theorem Walk.path_cut_cost {u v : V} (P : G.Walk u v) (S : Set V) (w : ℝ) :
    (P.arcs.map (fun a => if G.enters S a ∨ G.enters Sᶜ a then w else 0)).sum =
      ((P.crossings G S : ℝ) + (P.crossings G Sᶜ : ℝ)) * w := by
  induction P with
  | nil => simp [Walk.arcs, Walk.crossings]
  | cons a P ih =>
    have he (T : Set V) : (Walk.cons a P).crossings G T =
        (if G.enters T a then 1 else 0) + P.crossings G T := rfl
    simp only [Walk.arcs, List.map_cons, List.sum_cons, ih, he, Nat.cast_add]
    by_cases h₁ : G.enters S a <;> by_cases h₂ : G.enters Sᶜ a <;> simp [h₁, h₂]
    · exact (h₁.1 (by simpa using h₂.1)).elim
    · ring
    · ring

variable [Fintype A]

/-- Sum the actual arc occurrences first, then the dual cut contributions. -/
theorem Walk.path_laminar_cost {u v : V} (P : G.Walk u v)
    (family : Finset (Finset V)) (weight : Finset V → ℝ) (c : A → ℝ)
    (hc : ∀ a, c a = ∑ L ∈ family,
      if G.enters (↑L : Set V) a ∨ G.enters (↑L : Set V)ᶜ a then weight L else 0) :
    multisetCost c P.counts = ∑ L ∈ family,
      ((P.crossings G (↑L : Set V) : ℝ) + (P.crossings G (↑L : Set V)ᶜ : ℝ)) * weight L := by
  have swap (f : Finset V → A → ℝ) (l : List A) :
      (l.map (fun a => ∑ L ∈ family, f L a)).sum = ∑ L ∈ family, (l.map (f L)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Finset.sum_add_distrib]
  rw [P.multisetCost_eq_arc_sum]
  rw [show c = (fun a => ∑ L ∈ family,
    if G.enters (↑L : Set V) a ∨ G.enters (↑L : Set V)ᶜ a then weight L else 0) from funext hc, swap]
  exact Finset.sum_congr rfl (fun L _ => Walk.path_cut_cost G P _ _)

/-- The two support walks pay exactly twice the weight of the positive cuts
visited by their union. This is derived from their cut budget. -/
theorem two_walk_cost_eq_visited_mass {s t : V} (P Q : G.Walk s t)
    (family : Finset (Finset V)) (weight : Finset V → ℝ) (c : A → ℝ)
    (hc : ∀ a, c a = ∑ L ∈ family,
      if G.enters (↑L : Set V) a ∨ G.enters (↑L : Set V)ᶜ a then weight L else 0)
    (hs : ∀ L ∈ family, s ∉ L) (ht : ∀ L ∈ family, t ∉ L)
    (hbudget : ∀ L ∈ family,
      P.crossings G (↑L : Set V) + P.crossings G (↑L : Set V)ᶜ +
        Q.crossings G (↑L : Set V) + Q.crossings G (↑L : Set V)ᶜ ≤ 2) :
    multisetCost c P.counts + multisetCost c Q.counts = ∑ L ∈ family,
      if ((↑L : Set V) ∩ (P.vertices ∪ Q.vertices)).Nonempty then 2 * weight L else 0 := by
  rw [Walk.path_laminar_cost G P family weight c hc,
    Walk.path_laminar_cost G Q family weight c hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L hL
  have h := (G.two_walk_cut_charge P Q (↑L : Set V) (hs L hL) (ht L hL) (hbudget L hL)).2
  have hr := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] at hr
  rw [← add_mul]
  by_cases hv : ((↑L : Set V) ∩ (P.vertices ∪ Q.vertices)).Nonempty
  · simp only [if_pos hv] at hr ⊢
    rw [show (P.crossings G (↑L : Set V) : ℝ) + (P.crossings G (↑L : Set V)ᶜ : ℝ) +
        ((Q.crossings G (↑L : Set V) : ℝ) + (Q.crossings G (↑L : Set V)ᶜ : ℝ)) = 2 by linarith]
  · simp only [if_neg hv] at hr ⊢
    rw [show (P.crossings G (↑L : Set V) : ℝ) + (P.crossings G (↑L : Set V)ᶜ : ℝ) +
        ((Q.crossings G (↑L : Set V) : ℝ) + (Q.crossings G (↑L : Set V)ᶜ : ℝ)) = 0 by linarith,
      zero_mul]

/-- Any visited dual mass lies between zero and the full dual mass. -/
theorem visited_mass_bounds (family : Finset (Finset V)) (weight : Finset V → ℝ)
    (hweight : ∀ L ∈ family, 0 ≤ weight L) (U : Set V) :
    0 ≤ (∑ L ∈ family, if ((↑L : Set V) ∩ U).Nonempty then 2 * weight L else 0) ∧
      (∑ L ∈ family, if ((↑L : Set V) ∩ U).Nonempty then 2 * weight L else 0) ≤
        ∑ L ∈ family, 2 * weight L := by
  constructor
  · exact Finset.sum_nonneg (fun L hL => by split <;> positivity [hweight L hL])
  · apply Finset.sum_le_sum
    intro L hL
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hweight L hL)

/-- Retaining the visited vertices retains at least their dual coverage. -/
theorem visited_mass_mono (family : Finset (Finset V)) (weight : Finset V → ℝ)
    (hweight : ∀ L ∈ family, 0 ≤ weight L) {U Z : Set V} (hUZ : U ⊆ Z) :
    (∑ L ∈ family, if ((↑L : Set V) ∩ U).Nonempty then 2 * weight L else 0) ≤
      ∑ L ∈ family, if ((↑L : Set V) ∩ Z).Nonempty then 2 * weight L else 0 := by
  apply Finset.sum_le_sum
  intro L hL
  by_cases hU : ((↑L : Set V) ∩ U).Nonempty
  · obtain ⟨v, hv, hvU⟩ := hU
    have hZ : ((↑L : Set V) ∩ Z).Nonempty := ⟨v, hv, hUZ hvU⟩
    simp [hZ, show ((↑L : Set V) ∩ U).Nonempty from ⟨v, hv, hvU⟩]
  · simp only [if_neg hU]
    split <;> positivity [hweight L hL]


omit [Fintype A] in
/-- Arc ranks cannot decrease along any actual support walk. -/
theorem Walk.monotone_rank {u v : V} (P : G.Walk u v) (rank : V → ℕ)
    (hmono : ∀ a, rank (G.tail a) ≤ rank (G.head a)) : rank u ≤ rank v := by
  induction P with
  | nil => exact le_rfl
  | cons a P ih => exact (hmono a).trans ih

omit [Fintype A] in
/-- Strong connectivity places a positive cut in one rank fiber. The two
support walks visit every fiber, so their cut budget makes containment proper. -/
theorem positive_cut_unique_component {k : ℕ} (rank : V → Fin k)
    (W : Fin k → Finset V) (hW : ∀ i v, v ∈ W i ↔ rank v = i)
    (hmono : ∀ a, (rank (G.tail a)).val ≤ (rank (G.head a)).val)
    {s t : V} (P Q : G.Walk s t) (L : Finset V) (hne : L.Nonempty)
    (hconn : ∀ u v, u ∈ L → v ∈ L → Nonempty (G.Walk u v))
    (hs : s ∉ L) (ht : t ∉ L)
    (hbudget : P.crossings G (↑L : Set V) + P.crossings G (↑L : Set V)ᶜ +
      Q.crossings G (↑L : Set V) + Q.crossings G (↑L : Set V)ᶜ ≤ 2)
    (hP : ∀ i, ∃ v ∈ P.vertices, rank v = i)
    (hQ : ∀ i, ∃ v ∈ Q.vertices, rank v = i) :
    ∃! i, L ⊂ W i := by
  obtain ⟨u, hu⟩ := hne
  have hsub : L ⊆ W (rank u) := by
    intro v hv
    apply (hW _ _).mpr
    apply Fin.ext
    obtain ⟨R⟩ := hconn v u hv hu
    obtain ⟨T⟩ := hconn u v hu hv
    exact le_antisymm (Walk.monotone_rank G R (fun v => (rank v).val) hmono)
      (Walk.monotone_rank G T (fun v => (rank v).val) hmono)
  have hproper : L ≠ W (rank u) := by
    intro heq
    obtain ⟨v, hv, hvr⟩ := hP (rank u)
    obtain ⟨w, hw, hwr⟩ := hQ (rank u)
    apply (G.two_walk_cut_charge P Q (↑L : Set V) hs ht hbudget).1
    exact ⟨⟨v, heq.symm ▸ (hW _ _).mpr hvr, hv⟩,
      ⟨w, heq.symm ▸ (hW _ _).mpr hwr, hw⟩⟩
  refine ⟨rank u, lt_of_le_of_ne hsub hproper, ?_⟩
  intro j hj
  exact ((hW j u).mp (hj.le hu)).symm

/-- Proper descendants are partitioned by the unique component containing
each positive laminar set. The identity holds for any assigned charges. -/
theorem component_mass_partition {J : Type} [Fintype J]
    (family : Finset (Finset V)) (weight : Finset V → ℝ) (W : J → Finset V)
    (hpart : ∀ L ∈ family, ∃! i, L ⊂ W i) :
    (∑ i, ATSP.volume family weight (W i)) = ∑ L ∈ family, weight L := by
  classical
  unfold ATSP.volume ATSP.descendants
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L hL
  obtain ⟨i, hi, huniq⟩ := hpart L hL
  rw [Finset.sum_eq_single i]
  · exact if_pos hi
  · intro j _ hji
    exact if_neg (fun hj => hji (huniq j hj))
  · simp

/-- Summing regional coverage counts each original positive cut once. -/
theorem component_coverage_partition {J : Type} [Fintype J]
    (family : Finset (Finset V)) (weight : Finset V → ℝ) (W : J → Finset V)
    (hpart : ∀ L ∈ family, ∃! i, L ⊂ W i) (U : Set V) :
    (∑ i, ∑ L ∈ ATSP.descendants family (W i),
      if ((↑L : Set V) ∩ U).Nonempty then 2 * weight L else 0) =
        ∑ L ∈ family, if ((↑L : Set V) ∩ U).Nonempty then 2 * weight L else 0 :=
  component_mass_partition family
    (fun L => if ((↑L : Set V) ∩ U).Nonempty then 2 * weight L else 0) W hpart


/-- A walk preserving both original visit sets has aggregate component
coverage at least the original two-walk induced cost. -/
theorem two_walk_cost_le_retained_coverage {J : Type} [Fintype J] {s t : V}
    (P Q R : G.Walk s t) (family : Finset (Finset V)) (weight : Finset V → ℝ)
    (c : A → ℝ) (W : J → Finset V)
    (hweight : ∀ L ∈ family, 0 ≤ weight L)
    (hc : ∀ a, c a = ∑ L ∈ family,
      if G.enters (↑L : Set V) a ∨ G.enters (↑L : Set V)ᶜ a then weight L else 0)
    (hs : ∀ L ∈ family, s ∉ L) (ht : ∀ L ∈ family, t ∉ L)
    (hbudget : ∀ L ∈ family,
      P.crossings G (↑L : Set V) + P.crossings G (↑L : Set V)ᶜ +
        Q.crossings G (↑L : Set V) + Q.crossings G (↑L : Set V)ᶜ ≤ 2)
    (hpart : ∀ L ∈ family, ∃! i, L ⊂ W i)
    (hretain : P.vertices ∪ Q.vertices ⊆ R.vertices) :
    multisetCost c P.counts + multisetCost c Q.counts ≤
      ∑ i, ∑ L ∈ ATSP.descendants family (W i),
        if ((↑L : Set V) ∩ R.vertices).Nonempty then 2 * weight L else 0 := by
  rw [G.two_walk_cost_eq_visited_mass P Q family weight c hc hs ht hbudget,
    component_coverage_partition family weight W hpart R.vertices]
  exact visited_mass_mono family weight hweight hretain

/-- Nonnegative original costs force the two actual walks to pay for twice
the terminal potential gap in induced costs. -/
theorem two_walk_potential_gap_le {s t : V} (P Q : G.Walk s t)
    (c cy : A → ℝ) (π : V → ℝ) (hnonneg : ∀ a, 0 ≤ c a)
    (hcy : ∀ a, cy a = c a + π (G.tail a) - π (G.head a)) :
    2 * (π s - π t) ≤ multisetCost cy P.counts + multisetCost cy Q.counts := by
  have hP := Walk.cost_potential G P c π
  have hQ := Walk.cost_potential G Q c π
  have heq : (fun a => c a + π (G.tail a) - π (G.head a)) = cy := (funext hcy).symm
  rw [heq] at hP hQ
  have hn (R : G.Walk s t) : 0 ≤ multisetCost c R.counts :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hnonneg a) (Nat.cast_nonneg _))
  linarith [hn P, hn Q]

/-- The augmented cost of each fixed nice path is between zero and the
proper-descendant mass of its region. -/
theorem LaminarPaths.augmentedCost_bounds [Fintype V] (D : G.StronglyLaminar)
    (P : G.LaminarPaths D.family)
    (W : {W : Finset V // W ∈ D.family ∨ W = Finset.univ}) (u v : ↥(W.1 : Set V)) :
    0 ≤ P.augmentedCost G D W u v ∧ P.augmentedCost G D W u v ≤ D.regionVolume G W.1 := by
  unfold LaminarPaths.augmentedCost
  rw [P.coverage_identity G D W u v]
  exact visited_mass_bounds (ATSP.descendants D.family W.1) D.weight
    (fun L hL => (D.positive L (Finset.mem_filter.mp hL).1).le) (P.path W u v).vertices

/-- Any attained maximum over the fixed nice paths obeys the same mass
bounds; the statement cannot be satisfied by an unconnected price variable. -/
theorem LaminarPaths.diameter_bounds [Fintype V] (D : G.StronglyLaminar)
    (P : G.LaminarPaths D.family)
    (W : {W : Finset V // W ∈ D.family ∨ W = Finset.univ}) {d : ℝ}
    (hattained : ∃ u v, P.augmentedCost G D W u v = d) :
    0 ≤ d ∧ d ≤ D.regionVolume G W.1 := by
  obtain ⟨u, v, rfl⟩ := hattained
  exact P.augmentedCost_bounds G D W u v

/-- Summing the per-component nice-path bounds gives the global diameter
bound once component masses have been identified with the original dual mass. -/
theorem sum_diameter_bounds {J : Type} [Fintype J] (d m : J → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ m i) {M : ℝ} (hm : ∑ i, m i = M) :
    0 ≤ (∑ i, d i) ∧ (∑ i, d i) ≤ M := by
  exact ⟨Finset.sum_nonneg (fun i _ => (hd i).1),
    (Finset.sum_le_sum (fun i _ => (hd i).2)).trans_eq hm⟩

end
end ATSP.Network
