import ATSP.PathCompletion
import ATSP.LaminarPaths
import ATSP.Cuts
import ATSP.QuotientFeasibility

/-!
The external path normalization is stated on the positive optimal support,
with an explicit embedding back into the original instance. Its ingredients
are the path relaxation, complementary slackness, and Traub--Vygen Lemmas
9.9, 9.10, and 9.16. In the external normalization theorem one first chooses
an optimal dual minimizing the terminal potential difference, as required
by Lemma 9.16. No new initial walk or completion cost estimate is imported.

The fresh-vertex closure and its feasibility are proved below. Component
containment of positive laminar sets is a separate, derived premise of the
laminar extension, not part of the external normalization data.
-/

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- The standard asymmetric path relaxation: unit source-to-sink divergence
and an outgoing unit cut for every nonempty set avoiding the sink. -/
def PathFeasible (s t : V) (x : A → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧
  (∀ v, G.outdegree x v - G.indegree x v =
    (if v = s then 1 else 0) - (if v = t then 1 else 0)) ∧
  ∀ S : Set V, S.Nonempty → t ∉ S → 1 ≤ G.incoming x Sᶜ

def pathLPValue (c : A → ℝ) (s t : V) : ℝ :=
  sInf {z | ∃ x : A → ℝ, G.PathFeasible s t x ∧ cost c x = z}

/-- The ordered strongly connected support components supplied by Lemma 9.9.
Every intercomponent arc moves exactly one place forward. -/
structure PathComponents (x : A → ℚ) (s t : V) where
  count : ℕ
  count_pos : 0 < count
  rank : V → Fin count
  nonempty : ∀ i, ∃ v, rank v = i
  first : (rank s).val = 0
  last : (rank t).val + 1 = count
  adjacent : ∀ a, rank (G.head a) = rank (G.tail a) ∨
    (rank (G.head a)).val = (rank (G.tail a)).val + 1
  internalConnected : ∀ i u v, rank u = i → rank v = i →
    ∃ P : G.Walk u v, ∀ z ∈ P.vertices, rank z = i
  incoming : ∀ i, i.val ≠ 0 → G.incoming x {v | rank v = i} = 1

variable {G}

def PathComponents.part {x : A → ℚ} {s t : V}
    (K : G.PathComponents x s t) (i : Fin K.count) : Finset V :=
  Finset.univ.filter (fun v => K.rank v = i)

@[simp] theorem PathComponents.mem_part {x : A → ℚ} {s t : V}
    (K : G.PathComponents x s t) (i : Fin K.count) (v : V) :
    v ∈ K.part i ↔ K.rank v = i := by simp [PathComponents.part]

variable (G)

/-- The explicit facts imported from path LP normalization on its positive
support. The two paths are actual walks, with the combined cut-crossing
bound; neither new initial walk is assumed here. -/
structure PathNormalizedData (c : A → ℝ) (s t : V) where
  distinct : s ≠ t
  cost_nonneg : ∀ a, 0 ≤ c a
  x : A → ℚ
  support : ∀ a, 0 < x a
  feasible : G.PathFeasible s t (fun a => (x a : ℝ))
  optimal : cost c (fun a => (x a : ℝ)) = G.pathLPValue c s t
  family : Finset (Finset V)
  laminar : ATSP.Laminar family
  weight : Finset V → ℝ
  positive : ∀ L ∈ family, 0 < weight L
  excludes_s : ∀ L ∈ family, s ∉ L
  excludes_t : ∀ L ∈ family, t ∉ L
  internalConnected : ∀ L ∈ family, ∀ u v, u ∈ L → v ∈ L →
    ∃ P : G.Walk u v, P.vertices ⊆ (↑L : Set V)
  tight : ∀ L ∈ family, G.incoming x (↑L : Set V) = 1
  potential : V → ℝ
  support_cost : ∀ a,
    (∑ L ∈ family, if G.enters (↑L : Set V) a ∨ G.enters (↑L : Set V)ᶜ a
      then weight L else 0) = c a + potential (G.tail a) - potential (G.head a)
  lp_eq : G.pathLPValue c s t = (∑ L ∈ family, 2 * weight L) - potential s + potential t
  components : G.PathComponents x s t
  P1 : G.Walk s t
  P2 : G.Walk s t
  two_crossings : ∀ L ∈ family,
    P1.crossings G (↑L : Set V) + P1.crossings G (↑L : Set V)ᶜ +
      P2.crossings G (↑L : Set V) + P2.crossings G (↑L : Set V)ᶜ ≤ 2

variable {G}

def PathNormalizedData.arcCost {c : A → ℝ} {s t : V} (N : G.PathNormalizedData c s t) (a : A) : ℝ :=
  ∑ L ∈ N.family, if G.enters (↑L : Set V) a ∨ G.enters (↑L : Set V)ᶜ a
    then N.weight L else 0

def PathNormalizedData.mass {c : A → ℝ} {s t : V} (N : G.PathNormalizedData c s t) : ℝ :=
  ∑ L ∈ N.family, 2 * N.weight L

/-- The support reduction preserves individual arcs and their endpoints,
costs, and the actual original LP optimum; it does not assume a final ratio. -/
structure PathSupportEmbedding {A₀ : Type} [Fintype A₀]
    (G₀ : Network V A₀) (c₀ : A₀ → ℝ) (G : Network V A) (c : A → ℝ) (s t : V) where
  arc : A → A₀
  injective : Function.Injective arc
  tail_eq : ∀ a, G₀.tail (arc a) = G.tail a
  head_eq : ∀ a, G₀.head (arc a) = G.head a
  cost_eq : ∀ a, c₀ (arc a) = c a
  lp_eq : G.pathLPValue c s t = G₀.pathLPValue c₀ s t

/-- Explicit external normalization theorem boundary. Its proof must choose
a minimum-terminal-gap optimal dual before applying Lemma 9.16, and return
the positive optimal support with the properties above. -/
def PathNormalizationExistence : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (G : Network V A) (c : A → ℝ) (s t : V),
    s ≠ t → (∀ a, 0 ≤ c a) → (∃ x, G.PathFeasible s t x) →
    ∃ (E : Type) (_ : Fintype E) (H : Network V E) (d : E → ℝ),
      Nonempty (H.PathNormalizedData d s t) ∧ Nonempty (PathSupportEmbedding G c H d s t)

variable (G)

/-- The source-to-sink divergence sums to the corresponding cut imbalance. -/
theorem path_cut_imbalance {s t : V} {x : A → ℝ} (hx : G.PathFeasible s t x) (S : Set V) :
    G.incoming x Sᶜ - G.incoming x S =
      (if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0) := by
  have hv (v : V) : G.indegree x v - G.outdegree x v =
      (if v = t then 1 else 0) - (if v = s then 1 else 0) := by
    linarith [hx.2.1 v]
  have hs (w : V) :
      (∑ v : V, if v ∈ S then (if v = w then (1 : ℝ) else 0) else 0) =
        if w ∈ S then 1 else 0 := by
    have he (v : V) :
        (if v ∈ S then (if v = w then (1 : ℝ) else 0) else 0) =
          if v = w then (if w ∈ S then 1 else 0) else 0 := by
      by_cases h : v = w <;> simp [h]
    simp_rw [he]
    simp
  have hi := G.cut_imbalance x S
  have he (v : V) :
      (if v ∈ S then (if v = t then (1 : ℝ) else 0) - (if v = s then 1 else 0) else 0) =
        (if v ∈ S then (if v = t then 1 else 0) else 0) -
          (if v ∈ S then (if v = s then 1 else 0) else 0) := by
    split <;> simp
  simp_rw [hv, he] at hi
  rw [Finset.sum_sub_distrib, hs, hs] at hi
  linarith

/-- Each auxiliary arc receives one unit, while all supported original
coordinates retain their rational primal values. -/
def pathExtensionFlow (x : A → ℚ) : A ⊕ Bool → ℚ := Sum.elim x (fun _ => 1)

omit [Fintype V] in
private theorem extension_incoming {R : Type} [AddCommMonoidWithOne R]
    {s t : V} (x : A → R) (S : Set V) :
    (G.pathExtension s t).incoming (Sum.elim x (fun _ => (1 : R))) (some '' S) =
      G.incoming x S + (if s ∈ S then 1 else 0) := by
  have hmem (v : V) : some v ∈ some '' S ↔ v ∈ S := by simp
  have hin (a : A) : (G.pathExtension s t).enters (some '' S) (.inl a) ↔ G.enters S a := by
    change (some (G.tail a) ∉ some '' S ∧ some (G.head a) ∈ some '' S) ↔ _
    rw [hmem, hmem]
    rfl
  have hfalse : ¬ (G.pathExtension s t).enters (some '' S) (.inr false) := by
    simp [pathExtension, enters]
  have htrue : (G.pathExtension s t).enters (some '' S) (.inr true) ↔ s ∈ S := by
    simp [pathExtension, enters]
  unfold incoming
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Sum.elim_inl, Sum.elim_inr, hin, hfalse, htrue, if_false, add_zero]

/-- The fresh return vertex closes a feasible path flow to a feasible
subtour circulation, including the case of one original component. -/
theorem pathExtension_feasible {s t : V} {x : A → ℝ} (hx : G.PathFeasible s t x) :
    (G.pathExtension s t).SubtourFeasible (Sum.elim x (fun _ => (1 : ℝ))) := by
  let H := G.pathExtension s t
  let y : A ⊕ Bool → ℝ := Sum.elim x (fun _ => 1)
  have hy : ∀ a, 0 ≤ y a := by
    intro a
    cases a with
    | inl a => exact hx.1 a
    | inr b => norm_num [y]
  have hbal : H.Balanced y := by
    intro v
    cases v with
    | none => simp [H, y, indegree, outdegree, Fintype.sum_sum_type, pathExtension]
    | some v =>
      have hv := hx.2.1 v
      simp only [H, y, indegree, outdegree, Fintype.sum_sum_type, Fintype.sum_bool,
        pathExtension, Sum.elim_inl, Sum.elim_inr, Option.some.injEq,
        Bool.false_eq_true, reduceCtorEq, ↓reduceIte, zero_add, add_zero]
      change G.indegree x v + (if s = v then 1 else 0) =
        G.outdegree x v + (if t = v then 1 else 0)
      simp only [eq_comm] at hv
      linarith
  have hcut (S : Set (Option V)) (hS : S.Nonempty) (hr : none ∉ S) : 1 ≤ H.incoming y S := by
    let T : Set V := {v | some v ∈ S}
    have heq : S = some '' T := by
      ext v
      cases v <;> simp [T, hr]
    have hT : T.Nonempty := by
      obtain ⟨v, hv⟩ := hS
      cases v with
      | none => exact (hr hv).elim
      | some v => exact ⟨v, hv⟩
    rw [heq]
    change 1 ≤ (G.pathExtension s t).incoming (Sum.elim x (fun _ => 1)) (some '' T)
    rw [extension_incoming]
    have hi := G.path_cut_imbalance hx T
    by_cases ht : t ∈ T
    · have hn : 0 ≤ G.incoming x Tᶜ := by
        unfold incoming
        exact Finset.sum_nonneg (fun a _ => by split <;> simp [hx.1 a])
      simp only [if_pos ht] at hi
      linarith
    · have hc := hx.2.2 T hT ht
      simp only [if_neg ht] at hi
      linarith
  refine ⟨hy, hbal, ?_⟩
  intro S hS hproper
  by_cases hr : none ∈ S
  · rw [H.cut_balance hbal S]
    exact hcut Sᶜ (Set.nonempty_compl.mpr hproper) (by simpa)
  · exact hcut S hS hr

namespace Walk

variable {G}

omit [Fintype V] [Fintype A] in
/-- An extended walk avoiding the fresh vertex uses only original arcs.
The endpoint fallback is immaterial because neither endpoint can be fresh. -/
theorem remove_pathExtension {s t r : V} {u v : Option V}
    (P : (G.pathExtension s t).Walk u v) (hnone : none ∉ P.vertices) :
    ∃ Q : G.Walk (u.getD r) (v.getD r),
      Q.arcs.map Sum.inl = P.arcs ∧ some '' Q.vertices = P.vertices := by
  induction P with
  | nil u =>
    cases u with
    | none => exact (hnone (Walk.start_mem _)).elim
    | some u => exact ⟨.nil u, rfl, by simp [vertices]⟩
  | cons a P ih =>
    cases a with
    | inl a =>
      obtain ⟨Q, hQ, hV⟩ := ih (fun h => hnone (Or.inr h))
      refine ⟨.cons a Q, ?_, ?_⟩
      · change Sum.inl a :: Q.arcs.map Sum.inl = Sum.inl a :: P.arcs
        rw [hQ]
      · change some '' insert (G.tail a) Q.vertices = insert (some (G.tail a)) P.vertices
        rw [Set.image_insert_eq, hV]
    | inr b =>
      cases b
      · exact (hnone (Or.inr P.start_mem)).elim
      · exact (hnone (Or.inl rfl)).elim

omit [Fintype V] in
/-- A nice path internal to an original component projects to an actual
original walk, retaining all vertices and its cost for any arc prices. -/
theorem project_internal_pathExtension {s t u v : V} (W : Set V)
    (P : (G.pathExtension s t).Walk (some u) (some v))
    (hinside : P.vertices ⊆ some '' W) (c : A ⊕ Bool → ℝ) :
    ∃ Q : G.Walk u v, Q.vertices ⊆ W ∧ some '' Q.vertices = P.vertices ∧
      Q.arcs.map Sum.inl = P.arcs ∧
      multisetCost (fun a => c (.inl a)) Q.counts = multisetCost c P.counts := by
  have hn : none ∉ P.vertices := fun h => by simpa using hinside h
  obtain ⟨Q, hQ, hV⟩ := P.remove_pathExtension (r := s) hn
  dsimp only [Option.getD] at Q hQ hV
  refine ⟨Q, ?_, hV, hQ, ?_⟩
  · intro z hz
    have hh := hinside (hV ▸ (show some z ∈ some '' Q.vertices from ⟨z, hz, rfl⟩))
    simpa using hh
  · rw [P.multisetCost_eq_arc_sum, Q.multisetCost_eq_arc_sum, ← hQ, List.map_map]
    rfl

end Walk

variable {G}

/-- Lift an original vertex set into the graph with the fresh return vertex. -/
def pathLift (L : Finset V) : Finset (Option V) := L.image some

omit [Fintype V] in
@[simp] theorem mem_pathLift (L : Finset V) (v : V) : some v ∈ pathLift L ↔ v ∈ L := by
  simp [pathLift]

omit [Fintype V] in
@[simp] theorem none_not_mem_pathLift (L : Finset V) : none ∉ pathLift L := by simp [pathLift]

omit [Fintype V] in
@[simp] theorem coe_pathLift (L : Finset V) : (↑(pathLift L) : Set (Option V)) = some '' (↑L : Set V) := by
  ext v
  simp [pathLift]

omit [Fintype V] in
@[simp] theorem pathLift_subset {L J : Finset V} : pathLift L ⊆ pathLift J ↔ L ⊆ J := by
  constructor
  · intro h v hv
    simpa using h ((mem_pathLift L v).mpr hv)
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_pathLift J w).mpr (h hw)

omit [Fintype V] in
@[simp] theorem pathLift_inj {L J : Finset V} : pathLift L = pathLift J ↔ L = J := by
  constructor
  · intro h
    exact Finset.Subset.antisymm (pathLift_subset.mp h.subset) (pathLift_subset.mp h.symm.subset)
  · rintro rfl
    rfl

omit [Fintype V] in
@[simp] theorem pathLift_ssubset {L J : Finset V} : pathLift L ⊂ pathLift J ↔ L ⊂ J := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp

omit [Fintype V] in
@[simp] theorem pathLift_disjoint {L J : Finset V} : Disjoint (pathLift L) (pathLift J) ↔ Disjoint L J := by
  constructor
  · intro h
    exact Finset.disjoint_left.mpr (fun v hv hw => Finset.disjoint_left.mp h
      ((mem_pathLift L v).mpr hv) ((mem_pathLift J v).mpr hw))
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp h hw' ((mem_pathLift J w).mp hw)

private def pathUnlift (L : Finset (Option V)) : Finset V :=
  Finset.univ.filter (fun v => some v ∈ L)

@[simp] private theorem pathUnlift_lift (L : Finset V) : pathUnlift (pathLift L) = L := by
  ext v
  simp [pathUnlift]

namespace PathComponents

variable {x : A → ℚ} {s t : V} (K : G.PathComponents x s t)

theorem part_nonempty (i : Fin K.count) : (K.part i).Nonempty := by
  obtain ⟨v, hv⟩ := K.nonempty i
  exact ⟨v, (K.mem_part i v).mpr hv⟩

theorem part_disjoint {i j : Fin K.count} (h : i ≠ j) : Disjoint (K.part i) (K.part j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact h ((K.mem_part i v).mp hv |>.symm.trans ((K.mem_part j v).mp hw))

theorem part_injective : Function.Injective K.part := by
  intro i j h
  obtain ⟨v, hv⟩ := K.part_nonempty i
  have hw := h ▸ hv
  exact ((K.mem_part i v).mp hv).symm.trans ((K.mem_part j v).mp hw)

theorem first_incoming_zero (i : Fin K.count) (hi : i.val = 0) :
    G.incoming x (↑(K.part i) : Set V) = 0 := by
  unfold Network.incoming
  apply Finset.sum_eq_zero
  intro a _
  apply if_neg
  rintro ⟨ht, hh⟩
  have hh' := (K.mem_part i (G.head a)).mp hh
  rcases K.adjacent a with ha | ha
  · exact ht ((K.mem_part i (G.tail a)).mpr (ha.symm.trans hh'))
  · have he := congrArg Fin.val hh'
    omega

end PathComponents

namespace PathNormalizedData

variable {c : A → ℝ} {s t : V} (N : G.PathNormalizedData c s t)

/-- The additional members are precisely the original support components. -/
def componentFamily : Finset (Finset V) := Finset.univ.image N.components.part

def extensionFamily : Finset (Finset (Option V)) :=
  (N.family ∪ N.componentFamily).image pathLift

/-- Original positive weights are retained; newly adjoined component own
weights are one. No original component contains the fresh return vertex. -/
def extensionWeight (L : Finset (Option V)) : ℝ :=
  if pathUnlift L ∈ N.family then N.weight (pathUnlift L) else 1

@[simp] theorem extensionWeight_original {L : Finset V} (hL : L ∈ N.family) :
    N.extensionWeight (pathLift L) = N.weight L := by simp [extensionWeight, hL]

theorem original_ne_part (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i) {L : Finset V} (hL : L ∈ N.family) (i : Fin N.components.count) :
    L ≠ N.components.part i := by
  obtain ⟨j, hj⟩ := hcontain L hL
  intro heq
  by_cases hij : i = j
  · subst j
    exact hj.ne heq
  · obtain ⟨v, hv⟩ := N.components.part_nonempty i
    exact Finset.disjoint_left.mp (N.components.part_disjoint hij) hv (hj.le (heq ▸ hv))

theorem base_laminar (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i) : ATSP.Laminar (N.family ∪ N.componentFamily) := by
  have hcross (L : Finset V) (hL : L ∈ N.family) (i : Fin N.components.count) :
      Disjoint L (N.components.part i) ∨ L ⊆ N.components.part i := by
    obtain ⟨j, hj⟩ := hcontain L hL
    by_cases h : j = i
    · exact Or.inr (h ▸ hj.le)
    · exact Or.inl ((N.components.part_disjoint h).mono_left hj.le)
  constructor
  · intro L hL
    rcases Finset.mem_union.mp hL with hL | hL
    · exact N.laminar.1 L hL
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
      exact N.components.part_nonempty i
  · intro L hL J hJ
    rcases Finset.mem_union.mp hL with hL | hL <;>
      rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact N.laminar.2 L hL J hJ
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
      exact (hcross L hL i).imp_right Or.inl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
      rcases hcross J hJ i with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
      by_cases h : i = j
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inl (N.components.part_disjoint h)

theorem extension_laminar (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i) : ATSP.Laminar N.extensionFamily := by
  have hb := N.base_laminar hcontain
  constructor
  · intro L hL
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨v, hv⟩ := hb.1 J hJ
    exact ⟨some v, (mem_pathLift J v).mpr hv⟩
  · intro L hL J hJ
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.mp hJ
    rcases hb.2 L₀ hL₀ J₀ hJ₀ with h | h | h
    · exact Or.inl (pathLift_disjoint.mpr h)
    · exact Or.inr (Or.inl (pathLift_subset.mpr h))
    · exact Or.inr (Or.inr (pathLift_subset.mpr h))

/-- Both the original positive sets and the adjoined components are tight
for the closed flow. The first component receives its unit from the fresh arc. -/
theorem extension_tight (L : Finset (Option V)) (hL : L ∈ N.extensionFamily) :
    (G.pathExtension s t).incoming (pathExtensionFlow N.x) (↑L : Set (Option V)) = 1 := by
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
  rw [coe_pathLift]
  change (G.pathExtension s t).incoming (Sum.elim N.x (fun _ => 1)) (some '' (↑J : Set V)) = 1
  rw [extension_incoming]
  rcases Finset.mem_union.mp hJ with hJ | hJ
  · rw [N.tight J hJ]
    simp [N.excludes_s J hJ]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    by_cases hi : i.val = 0
    · rw [N.components.first_incoming_zero i hi]
      have hs : s ∈ N.components.part i := (N.components.mem_part i s).mpr
        (Fin.ext (N.components.first.trans hi.symm))
      simp [hs]
    · have hsame : (↑(N.components.part i) : Set V) = {v | N.components.rank v = i} := by
        ext v
        simp
      rw [hsame, N.components.incoming i hi]
      have hs : N.components.rank s ≠ i := fun h => hi
        ((congrArg Fin.val h).symm.trans N.components.first)
      simp [hs]

/-- The actual strongly laminar invocation instance: the original positive
support, two fresh return arcs, and positive own weights on the components. -/
def extension (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i) :
    (G.pathExtension s t).StronglyLaminar where
  family := N.extensionFamily
  laminar := N.extension_laminar hcontain
  proper := by
    intro L hL heq
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hL
    have hn : none ∈ (↑(pathLift J) : Set (Option V)) := heq.symm ▸ Set.mem_univ none
    exact none_not_mem_pathLift J hn
  weight := N.extensionWeight
  positive := by
    intro L hL
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hL
    unfold extensionWeight
    rw [pathUnlift_lift]
    split
    · exact N.positive J ‹J ∈ N.family›
    · norm_num
  x := pathExtensionFlow N.x
  support := by
    intro a
    cases a with
    | inl a => exact N.support a
    | inr b => norm_num [pathExtensionFlow]
  feasible := by
    have h := G.pathExtension_feasible N.feasible
    convert h using 1
    funext a
    cases a <;> simp [pathExtensionFlow]
  tight := N.extension_tight
  connected := by
    have h := G.pathExtension_feasible N.feasible
    exact subtour_walks _ h
  internalConnected := by
    intro L hL u v hu hv
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨u, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v, hv₀, rfl⟩ := Finset.mem_image.mp hv
    have hpath : ∃ P : G.Walk u v, P.vertices ⊆ (↑J : Set V) := by
      rcases Finset.mem_union.mp hJ with hJ | hJ
      · exact N.internalConnected J hJ u v hu₀ hv₀
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
        obtain ⟨P, hP⟩ := N.components.internalConnected i u v
          ((N.components.mem_part i u).mp hu₀) ((N.components.mem_part i v).mp hv₀)
        exact ⟨P, fun z hz => (N.components.mem_part i z).mpr (hP z hz)⟩
    obtain ⟨P, hP⟩ := hpath
    refine ⟨P.inPathExtension s t, ?_⟩
    rw [Walk.inPathExtension_vertices, coe_pathLift]
    exact Set.image_mono hP

/-- Adjoining the SCC own sets adds no proper descendant of a component. -/
theorem extension_descendants (i : Fin N.components.count) :
    ATSP.descendants N.extensionFamily (pathLift (N.components.part i)) =
      (ATSP.descendants N.family (N.components.part i)).image pathLift := by
  classical
  ext L
  constructor
  · intro hL
    simp only [ATSP.descendants, Finset.mem_filter] at hL
    obtain ⟨hL, hproper⟩ := hL
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
    have hj := pathLift_ssubset.mp hproper
    rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨hJ, hj⟩, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
      obtain ⟨v, hv⟩ := N.components.part_nonempty j
      have hij : j = i := ((N.components.mem_part j v).mp hv).symm.trans
        ((N.components.mem_part i v).mp (hj.le hv))
      subst j
      exact (lt_irrefl _ hj).elim
  · intro hL
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hJ, hj⟩ := Finset.mem_filter.mp hJ
    simp only [ATSP.descendants, Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr
      ⟨J, Finset.mem_union_left _ hJ, rfl⟩, pathLift_ssubset.mpr hj⟩

/-- The original component volume is unchanged by its temporary own weight. -/
theorem extension_volume (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i)
    (i : Fin N.components.count) :
    (N.extension hcontain).regionVolume (G.pathExtension s t) (pathLift (N.components.part i)) =
      ATSP.volume N.family (fun L => 2 * N.weight L) (N.components.part i) := by
  classical
  change (∑ L ∈ ATSP.descendants N.extensionFamily (pathLift (N.components.part i)),
    2 * N.extensionWeight L) = _
  rw [N.extension_descendants, Finset.sum_image (fun _ _ _ _ h => pathLift_inj.mp h)]
  apply Finset.sum_congr rfl
  intro L hL
  rw [N.extensionWeight_original (Finset.mem_filter.mp hL).1]

/-- Every endpoint charge internal to a component uses exactly its original
proper-descendant weights. -/
theorem extension_endpointWeight (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i)
    (i : Fin N.components.count) (v : V) :
    (N.extension hcontain).endpointWeight (G.pathExtension s t) (pathLift (N.components.part i)) (some v) =
      ∑ L ∈ ATSP.descendants N.family (N.components.part i), if v ∈ L then N.weight L else 0 := by
  classical
  unfold StronglyLaminar.endpointWeight
  dsimp only [extension]
  rw [N.extension_descendants, Finset.sum_image (fun _ _ _ _ h => pathLift_inj.mp h)]
  apply Finset.sum_congr rfl
  intro L hL
  simp only [mem_pathLift, N.extensionWeight_original (Finset.mem_filter.mp hL).1]

/-- A completed path's common inherited backbone has precisely the original
coverage within each component; the fresh vertex contributes no descendant. -/
theorem extension_coverage (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i)
    (i : Fin N.components.count) (Q : G.Walk s t) :
    (N.extension hcontain).regionCoverage (G.pathExtension s t)
      (pathLift (N.components.part i)) Q.extensionBackbone =
      ∑ L ∈ ATSP.descendants N.family (N.components.part i),
        if ((↑L : Set V) ∩ Q.vertices).Nonempty then 2 * N.weight L else 0 := by
  classical
  change (∑ L ∈ ATSP.descendants N.extensionFamily (pathLift (N.components.part i)),
    if ((↑L : Set (Option V)) ∩ Q.extensionBackbone.vertices).Nonempty then 2 * N.extensionWeight L else 0) = _
  rw [N.extension_descendants, Finset.sum_image (fun _ _ _ _ h => pathLift_inj.mp h)]
  apply Finset.sum_congr rfl
  intro L hL
  rw [N.extensionWeight_original (Finset.mem_filter.mp hL).1]
  have hhit : ((↑(pathLift L) : Set (Option V)) ∩ Q.extensionBackbone.vertices).Nonempty ↔
      ((↑L : Set V) ∩ Q.vertices).Nonempty := by
    rw [coe_pathLift, Walk.extensionBackbone_vertices]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, hw⟩
      rcases hw with h | ⟨z, hz, he⟩
      · cases h
      · cases Option.some.inj he
        exact ⟨v, hv, hz⟩
    · rintro ⟨v, hv, hq⟩
      exact ⟨some v, ⟨v, hv, rfl⟩, Or.inr ⟨v, hq, rfl⟩⟩
  rw [hhit]

/-- Added component own weights charge only component boundaries, hence
leave every original internal arc at its original induced price. -/
theorem extension_internal_arcCost
    (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i) (a : A)
    (hsame : N.components.rank (G.head a) = N.components.rank (G.tail a)) :
    (N.extension hcontain).arcCost (G.pathExtension s t) (.inl a) = N.arcCost a := by
  classical
  have hdis : Disjoint N.family N.componentFamily := by
    apply Finset.disjoint_left.mpr
    intro L hL hC
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hC
    exact N.original_ne_part hcontain hL i hi.symm
  have hcross (L : Finset V) :
      ((G.pathExtension s t).enters (↑(pathLift L) : Set (Option V)) (.inl a) ∨
        (G.pathExtension s t).enters (↑(pathLift L) : Set (Option V))ᶜ (.inl a)) ↔
      (G.enters (↑L : Set V) a ∨ G.enters (↑L : Set V)ᶜ a) := by
    simp only [enters, pathExtension, Sum.elim_inl, Finset.mem_coe, mem_pathLift,
      Set.mem_compl_iff]
  change (∑ L ∈ (N.family ∪ N.componentFamily).image pathLift,
    if (G.pathExtension s t).enters (↑L : Set (Option V)) (.inl a) ∨
      (G.pathExtension s t).enters (↑L : Set (Option V))ᶜ (.inl a)
    then N.extensionWeight L else 0) = _
  rw [Finset.sum_image (fun _ _ _ _ h => pathLift_inj.mp h), Finset.sum_union hdis]
  have hz : (∑ L ∈ N.componentFamily,
      if (G.pathExtension s t).enters (↑(pathLift L) : Set (Option V)) (.inl a) ∨
        (G.pathExtension s t).enters (↑(pathLift L) : Set (Option V))ᶜ (.inl a)
      then N.extensionWeight (pathLift L) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro L hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
    have hm : G.head a ∈ N.components.part i ↔ G.tail a ∈ N.components.part i := by
      simp only [PathComponents.mem_part, hsame]
    apply if_neg
    rw [hcross]
    simp only [enters, Finset.mem_coe, Set.mem_compl_iff, hm]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro L hL
  simp only [hcross, N.extensionWeight_original hL]

/-- Internal augmentation multisets have the original induced cost, even
though the temporary component own weights change boundary prices. -/
theorem extension_internal_multisetCost
    (hcontain : ∀ L ∈ N.family, ∃ i, L ⊂ N.components.part i)
    (i : Fin N.components.count) (F : A ⊕ Bool → ℕ)
    (hF : (G.pathExtension s t).inside F (some '' (↑(N.components.part i) : Set V))) :
    multisetCost ((N.extension hcontain).arcCost (G.pathExtension s t)) F =
      multisetCost (Sum.elim N.arcCost (fun _ => 0)) F := by
  unfold multisetCost cost
  apply Finset.sum_congr rfl
  intro a _
  cases a with
  | inl a =>
    by_cases hz : F (.inl a) = 0
    · simp [hz]
    · have hh := hF (.inl a) (Nat.pos_of_ne_zero hz)
      have ht : G.tail a ∈ N.components.part i := by simpa [pathExtension] using hh.1
      have he : G.head a ∈ N.components.part i := by simpa [pathExtension] using hh.2
      rw [N.extension_internal_arcCost hcontain a
        (((N.components.mem_part i _).mp he).trans ((N.components.mem_part i _).mp ht).symm)]
      rfl
  | inr b => simp [G.pathExtension_internal_aux_zero hF b]

end PathNormalizedData

end
end ATSP.Network
