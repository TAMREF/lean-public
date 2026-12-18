import ATSP.MetricShortcut
import ATSP.CoverPacking

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A I : Type} (G : Network V A)

/-- The single labelled return arc closes an `s`--`t` walk. It is the
suppression of the degree-two auxiliary vertex used in the paper. -/
def pathClosure (s t : V) : Network V (A ⊕ Unit) where
  tail := Sum.elim G.tail (fun _ => t)
  head := Sum.elim G.head (fun _ => s)

namespace Walk

variable {G} {s t u v : V}

/-- Retain every original arc and its multiplicity in the closure. -/
def inPathClosure (s t : V) : {u v : V} → G.Walk u v → (G.pathClosure s t).Walk u v
  | _, _, .nil u => .nil u
  | _, _, .cons a P => @Walk.cons _ _ (G.pathClosure s t) (Sum.inl a) _ (P.inPathClosure s t)

@[simp] theorem inPathClosure_arcs (P : G.Walk u v) :
    (P.inPathClosure s t).arcs = P.arcs.map Sum.inl := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    change Sum.inl a :: (P.inPathClosure s t).arcs = Sum.inl a :: P.arcs.map Sum.inl
    exact congrArg (List.cons (Sum.inl a)) ih

@[simp] theorem inPathClosure_vertices (P : G.Walk u v) :
    (P.inPathClosure s t).vertices = P.vertices := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    change insert (G.tail a) (P.inPathClosure s t).vertices = insert (G.tail a) P.vertices
    exact congrArg (insert (G.tail a)) ih

/-- Close the walk with exactly one occurrence of the auxiliary return. -/
def closePath (P : G.Walk s t) : (G.pathClosure s t).Walk s s :=
  (P.inPathClosure s t).append (@Walk.cons _ _ (G.pathClosure s t) (Sum.inr ()) s (.nil s))

@[simp] theorem closePath_counts (P : G.Walk s t) :
    P.closePath.counts = Sum.elim P.counts (fun _ => 1) := by
  classical
  funext e
  cases e with
  | inl a => simp [closePath, counts, arcs_append, arcs,
      List.count_map_of_injective, Sum.inl_injective]
  | inr e =>
    cases e
    have hz : (P.inPathClosure s t).counts (.inr ()) = 0 :=
      Nat.eq_zero_of_not_pos (fun hp => by
        have hm := ((P.inPathClosure s t).counts_pos (.inr ())).mp hp
        simp at hm)
    rw [closePath, counts_append]
    change (P.inPathClosure s t).counts (.inr ()) + _ = 1
    rw [hz]
    simp [counts, arcs]

@[simp] theorem closePath_vertices (P : G.Walk s t) :
    P.closePath.vertices = P.vertices := by
  rw [closePath, vertices_append, inPathClosure_vertices]
  apply Set.union_eq_left.mpr
  intro v hv
  rcases hv with h | h
  · exact h ▸ P.end_mem
  · exact h ▸ P.start_mem

variable [Fintype A]

/-- A closed walk is a backbone, retaining the degenerate one-vertex case. -/
def backbone {r : V} (P : G.Walk r r) : G.Backbone where
  arcs := P.counts
  root := r
  balanced := P.balanced
  connected := by
    intro v hv
    obtain ⟨a, ha, ht | hh⟩ := hv
    · exact P.weakReach_of_counts_le (fun _ => le_rfl)
        (ht ▸ (P.endpoints_mem ((P.counts_pos a).mp ha)).1)
    · exact P.weakReach_of_counts_le (fun _ => le_rfl)
        (hh ▸ (P.endpoints_mem ((P.counts_pos a).mp ha)).2)

@[simp] theorem backbone_vertices {r : V} (P : G.Walk r r) :
    P.backbone.vertices = P.vertices := by
  apply Set.Subset.antisymm
  · intro v hv
    rcases hv with hv | ⟨a, ha, ht | hh⟩
    · exact hv ▸ P.start_mem
    · exact ht ▸ (P.endpoints_mem ((P.counts_pos a).mp ha)).1
    · exact hh ▸ (P.endpoints_mem ((P.counts_pos a).mp ha)).2
  · apply P.vertices_subset (Or.inl rfl)
    intro a ha
    exact Or.inr ⟨a, (P.counts_pos a).mpr ha, Or.inl rfl⟩

/-- The single-return backbone used only after projecting the fresh-vertex completion. -/
def pathBackbone (P : G.Walk s t) : (G.pathClosure s t).Backbone :=
  P.closePath.backbone

@[simp] theorem pathBackbone_arcs (P : G.Walk s t) :
    P.pathBackbone.arcs = Sum.elim P.counts (fun _ => 1) := P.closePath_counts

@[simp] theorem pathBackbone_vertices (P : G.Walk s t) :
    P.pathBackbone.vertices = P.vertices := by simp [pathBackbone]

end Walk

variable [Fintype A]

/-- Separate calls all attach to the same inherited backbone. Their union
is therefore Eulerian and spans every vertex covered by a call or the backbone. -/
theorem Backbone.augment_family_tour (B : G.Backbone) (S : Finset I)
    (W : I → Set V) (F : I → A → ℕ)
    (hF : ∀ i ∈ S, G.Augments (W i) B (F i))
    (hcover : ∀ v, v ∈ B.vertices ∨ ∃ i ∈ S, v ∈ W i) :
    G.Tour (B.arcs + ∑ i ∈ S, F i) := by
  refine ⟨G.balanced_add B.balanced (G.balanced_sum S F (fun i hi => (hF i hi).1)),
    B.root, ?_⟩
  intro v
  rcases hcover v with hB | ⟨i, hi, hv⟩
  · rcases hB with rfl | hB
    · exact .refl
    · exact G.weakReach_mono (fun a => Nat.le_add_right ..) (B.connected v hB)
  · apply G.weakReach_mono _ ((hF i hi).2.2 v hv)
    intro a
    exact Nat.add_le_add_left (sum_arcs_le hi a) _


namespace Walk

variable {G}

omit [Fintype A] in
/-- Remove the auxiliary label from a walk known not to use it. -/
theorem remove_path_return {s t u v : V} (P : (G.pathClosure s t).Walk u v)
    (h : Sum.inr () ∉ P.arcs) :
    ∃ Q : G.Walk u v, Q.arcs.map Sum.inl = P.arcs ∧ Q.vertices = P.vertices := by
  induction P with
  | nil => exact ⟨.nil _, rfl, rfl⟩
  | cons e P ih =>
    rcases e with a | ⟨⟩
    · obtain ⟨Q, ha, hv⟩ := ih (fun hn => h (List.mem_cons_of_mem _ hn))
      refine ⟨.cons a Q, ?_, ?_⟩
      · change Sum.inl a :: Q.arcs.map (Sum.inl : A → A ⊕ Unit) = Sum.inl a :: P.arcs
        rw [ha]
      · change insert (G.tail a) Q.vertices = insert (G.tail a) P.vertices
        rw [hv]
    · exact (h List.mem_cons_self).elim

end Walk

/-- Cutting the unique return occurrence in an Euler tour preserves every
original arc occurrence and every visited vertex. -/
theorem pathClosure_tour_to_walk [Fintype V] {s t : V} {F : A ⊕ Unit → ℕ}
    (hF : (G.pathClosure s t).Tour F) (hreturn : F (.inr ()) = 1) :
    ∃ P : G.Walk s t, (∀ a, P.counts a = F (.inl a)) ∧ ∀ v, v ∈ P.vertices := by
  classical
  obtain ⟨r, C, hC, hspan⟩ := Tour.euler_walk (G.pathClosure s t) hF
  have hone : C.counts (.inr ()) = 1 := by rw [hC, hreturn]
  have hmem : Sum.inr () ∈ C.arcs := (C.counts_pos _).mp (by omega)
  obtain ⟨pre, post, hcut, hvertices⟩ := C.cut_at_arc hmem
  have hcounts : pre.counts (.inr ()) + (1 + post.counts (.inr ())) = 1 := by
    simpa [Walk.counts, hcut, List.count_append, Nat.add_comm] using hone
  have hpre : Sum.inr () ∉ pre.arcs := fun hm => by
    have hp := (pre.counts_pos _).mpr hm
    omega
  have hpost : Sum.inr () ∉ post.arcs := fun hm => by
    have hp := (post.counts_pos _).mpr hm
    omega
  obtain ⟨P, harcs, hver⟩ := (post.append pre).remove_path_return (by
    rw [Walk.arcs_append]
    exact fun h => (List.mem_append.mp h).elim hpost hpre)
  change G.Walk s t at P
  change P.vertices = (post.append pre).vertices at hver
  refine ⟨P, ?_, ?_⟩
  · intro a
    have countSplice {E D T U : Type} {K : Network T E} {L : Network U D}
        {u v x y r q : T} {w z : U} (Q : L.Walk w z) (R : K.Walk u v)
        (pre : K.Walk x y) (post : K.Walk r q) (f : D → E) (hf : Function.Injective f)
        (skip : E) (d : D) (hskip : skip ≠ f d)
        (hR : R.arcs = pre.arcs ++ skip :: post.arcs)
        (hQ : Q.arcs.map f = post.arcs ++ pre.arcs) : Q.counts d = R.counts (f d) := by
      classical
      unfold Walk.counts
      have h := congrArg (fun ls : List E => ls.count (f d)) hQ
      rw [List.count_map_of_injective _ _ hf, List.count_append] at h
      rw [hR, List.count_append, List.count_cons]
      simp [hskip, h, Nat.add_comm]
    rw [← hC]
    exact countSplice P C pre post Sum.inl Sum.inl_injective (.inr ()) a
      (by simp) hcut (harcs.trans (Walk.arcs_append ..))
  · intro v
    rw [hver, Walk.vertices_append]
    have hv := (C.mem_vertexList v).mpr (hspan v)
    rw [hvertices, List.mem_append] at hv
    exact hv.elim (fun h => Or.inr ((pre.mem_vertexList v).mp h))
      (fun h => Or.inl ((post.mem_vertexList v).mp h))

/-- Potential terms telescope on an actual walk, including repeated arcs. -/
theorem Walk.cost_potential {s t : V} (P : G.Walk s t) (c : A → ℝ) (π : V → ℝ) :
    multisetCost (fun a => c a + π (G.tail a) - π (G.head a)) P.counts =
      multisetCost c P.counts + π s - π t := by
  rw [P.multisetCost_eq_arc_sum, P.multisetCost_eq_arc_sum]
  induction P with
  | nil => simp [Walk.arcs]
  | cons a P ih =>
    simp only [Walk.arcs, List.map_cons, List.sum_cons, ih]
    ring

/-- The fresh auxiliary vertex is outside every original component. The two
new labels are `false : t → r` and `true : r → s`. -/
def pathExtension (s t : V) : Network (Option V) (A ⊕ Bool) where
  tail := Sum.elim (fun a => some (G.tail a)) (fun b => if b then none else some t)
  head := Sum.elim (fun a => some (G.head a)) (fun b => if b then some s else none)

namespace Walk

variable {G} {s t u v : V}

/-- Embed a walk while retaining the original arc labels. -/
def inPathExtension (s t : V) : {u v : V} → G.Walk u v →
    (G.pathExtension s t).Walk (some u) (some v)
  | _, _, .nil u => .nil (some u)
  | _, _, .cons a P =>
    @Walk.cons _ _ (G.pathExtension s t) (Sum.inl a) _ (P.inPathExtension s t)

omit [Fintype A] in
@[simp] theorem inPathExtension_arcs (P : G.Walk u v) :
    (P.inPathExtension s t).arcs = P.arcs.map Sum.inl := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    change Sum.inl a :: (P.inPathExtension s t).arcs = Sum.inl a :: P.arcs.map Sum.inl
    exact congrArg (List.cons (Sum.inl a)) ih

omit [Fintype A] in
@[simp] theorem inPathExtension_vertices (P : G.Walk u v) :
    (P.inPathExtension s t).vertices = some '' P.vertices := by
  induction P with
  | nil => simp [inPathExtension, vertices]
  | cons a P ih =>
    change insert (some (G.tail a)) (P.inPathExtension s t).vertices =
      some '' insert (G.tail a) P.vertices
    rw [ih, Set.image_insert_eq]

/-- Add the two arcs through the fresh vertex to the initial walk. -/
def closePathExtension (P : G.Walk s t) : (G.pathExtension s t).Walk (some s) (some s) :=
  (P.inPathExtension s t).append
    (@Walk.cons _ _ (G.pathExtension s t) (Sum.inr false) _
      (@Walk.cons _ _ (G.pathExtension s t) (Sum.inr true) _ (.nil (some s))))

omit [Fintype A] in
@[simp] theorem closePathExtension_counts (P : G.Walk s t) :
    P.closePathExtension.counts = Sum.elim P.counts (fun _ => 1) := by
  classical
  funext e
  cases e with
  | inl a =>
    simp [closePathExtension, counts, arcs_append, arcs,
      List.count_map_of_injective, Sum.inl_injective]
  | inr b =>
    have hz : (P.inPathExtension s t).counts (.inr b) = 0 :=
      Nat.eq_zero_of_not_pos (fun hp => by
        have hm := ((P.inPathExtension s t).counts_pos (.inr b)).mp hp
        simp at hm)
    rw [closePathExtension, counts_append]
    change (P.inPathExtension s t).counts (.inr b) + _ = 1
    rw [hz]
    cases b <;> simp [counts, arcs]

omit [Fintype A] in
@[simp] theorem closePathExtension_vertices (P : G.Walk s t) :
    P.closePathExtension.vertices = insert none (some '' P.vertices) := by
  rw [closePathExtension, vertices_append, inPathExtension_vertices]
  change some '' P.vertices ∪ insert (some t) (insert none {some s}) = _
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr h
    · exact Or.inr (h ▸ ⟨t, P.end_mem, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (h ▸ ⟨s, P.start_mem, rfl⟩)
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h

/-- The common inherited backbone used in the component calls. -/
def extensionBackbone (P : G.Walk s t) : (G.pathExtension s t).Backbone :=
  P.closePathExtension.backbone

@[simp] theorem extensionBackbone_arcs (P : G.Walk s t) :
    P.extensionBackbone.arcs = Sum.elim P.counts (fun _ => 1) := P.closePathExtension_counts

@[simp] theorem extensionBackbone_vertices (P : G.Walk s t) :
    P.extensionBackbone.vertices = insert none (some '' P.vertices) := by
  simp [extensionBackbone]

end Walk

omit [Fintype A] in
/-- Internal component arcs never use either auxiliary label, even when
there is only one original component containing all of `V`. -/
theorem pathExtension_internal_aux_zero {s t : V} {W : Set V}
    {F : A ⊕ Bool → ℕ} (hF : (G.pathExtension s t).inside F (some '' W))
    (b : Bool) : F (.inr b) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  have h := hF (.inr b) hp
  cases b <;> simp [pathExtension] at h

/-- With the auxiliary coordinates zero, balance on the extended graph is
exactly balance of the retained original arcs. -/
theorem pathExtension_balanced_restrict {s t : V} {F : A ⊕ Bool → ℕ}
    (hF : (G.pathExtension s t).Balanced F) (hz : ∀ b, F (.inr b) = 0) :
    G.Balanced (fun a => F (.inl a)) := by
  intro v
  have hv := hF (some v)
  simpa [indegree, outdegree, Fintype.sum_sum_type, pathExtension, hz] using hv

omit [Fintype A] in
/-- Collapse the fresh vertex to the source. The arc `r → s` becomes a
reflexive step and `t → r` becomes the single labelled return. -/
theorem pathExtension_weakReach_project {s t : V} {F : A ⊕ Bool → ℕ}
    {u v : Option V} (h : (G.pathExtension s t).weakReach F u v) :
    (G.pathClosure s t).weakReach
      (Sum.elim (fun a => F (.inl a)) (fun _ => F (.inr false)))
      (u.getD s) (v.getD s) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ hstep ih =>
    apply ih.trans
    obtain ⟨e, he, hor⟩ := hstep
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases e with
      | inl a => exact Relation.ReflTransGen.single ⟨.inl a, he, Or.inl ⟨rfl, rfl⟩⟩
      | inr b =>
        cases b
        · exact Relation.ReflTransGen.single ⟨.inr (), he, Or.inl ⟨rfl, rfl⟩⟩
        · exact .refl
    · cases e with
      | inl a => exact Relation.ReflTransGen.single ⟨.inl a, he, Or.inr ⟨rfl, rfl⟩⟩
      | inr b =>
        cases b
        · exact Relation.ReflTransGen.single ⟨.inr (), he, Or.inr ⟨rfl, rfl⟩⟩
        · exact .refl

/-- Complete an actual initial walk using internal component augmentations.
The fresh vertex supplies connectivity but is absent from the resulting walk;
every original arc occurrence of the seed and augmentations is retained. -/
theorem complete_path_by_augmentations [Fintype V] {s t : V} (P : G.Walk s t)
    (S : Finset I) (W : I → Set V) (F : I → (A ⊕ Bool) → ℕ)
    (hF : ∀ i ∈ S, (G.pathExtension s t).Augments (some '' W i) P.extensionBackbone (F i))
    (hcover : ∀ v, v ∈ P.vertices ∨ ∃ i ∈ S, v ∈ W i) :
    ∃ Q : G.Walk s t,
      Q.counts = P.counts + ∑ i ∈ S, (fun a => F i (.inl a)) ∧ ∀ v, v ∈ Q.vertices := by
  classical
  let H : A ⊕ Bool → ℕ := ∑ i ∈ S, F i
  let f : A → ℕ := fun a => H (.inl a)
  have hz (b : Bool) : H (.inr b) = 0 := by
    simp only [H, Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i hi => G.pathExtension_internal_aux_zero (hF i hi).2.1 b)
  have hbal : G.Balanced f := G.pathExtension_balanced_restrict
    ((G.pathExtension s t).balanced_sum S F (fun i hi => (hF i hi).1)) hz
  have hbalLift : (G.pathClosure s t).Balanced (Sum.elim f (fun _ => 0)) := by
    intro v
    simpa [indegree, outdegree, Fintype.sum_sum_type, pathClosure] using hbal v
  have hTour := Backbone.augment_family_tour (G.pathExtension s t) P.extensionBackbone S
    (fun i => some '' W i) F hF (by
      intro v
      cases v with
      | none => exact Or.inl (by simp)
      | some v =>
        rcases hcover v with hv | ⟨i, hi, hv⟩
        · exact Or.inl (by simp only [Walk.extensionBackbone_vertices]; exact Or.inr ⟨v, hv, rfl⟩)
        · exact Or.inr ⟨i, hi, v, hv, rfl⟩)
  let X := P.extensionBackbone.arcs + H
  let Z := P.pathBackbone.arcs + Sum.elim f (fun _ => 0)
  have hproject : Sum.elim (fun a => X (.inl a)) (fun _ : Unit => X (.inr false)) = Z := by
    funext e
    cases e with
    | inl a => simp [X, Z, f, Walk.extensionBackbone_arcs, Walk.pathBackbone_arcs]
    | inr b => cases b; simp [X, Z, hz, Walk.extensionBackbone_arcs, Walk.pathBackbone_arcs]
  have hZ : (G.pathClosure s t).Tour Z := by
    obtain ⟨_, r, hr⟩ := hTour
    refine ⟨(G.pathClosure s t).balanced_add P.pathBackbone.balanced hbalLift, r.getD s, ?_⟩
    intro v
    have hreach := G.pathExtension_weakReach_project (hr (some v))
    change (G.pathClosure s t).weakReach
      (Sum.elim (fun a => X (.inl a)) (fun _ => X (.inr false))) (r.getD s) v at hreach
    rwa [hproject] at hreach
  have hreturn : Z (.inr ()) = 1 := by simp [Z, Walk.pathBackbone_arcs]
  obtain ⟨Q, hQ, hspan⟩ := G.pathClosure_tour_to_walk hZ hreturn
  refine ⟨Q, ?_, hspan⟩
  funext a
  simpa [Z, Walk.pathBackbone_arcs, f, H, Finset.sum_apply] using hQ a

/-- Assigning zero cost to the auxiliary arcs makes extension cost exactly
the multiset cost of the retained original arcs. -/
theorem pathExtension_cost_restrict (c : A → ℝ) (F : A ⊕ Bool → ℕ) :
    multisetCost (Sum.elim c (fun _ => 0)) F = multisetCost c (fun a => F (.inl a)) := by
  simp [multisetCost, cost, Fintype.sum_sum_type]

/-- The graph completion cost identity before converting from induced costs
to original costs. No nonnegativity or metric assumption is needed. -/
theorem complete_path_cost [Fintype V] {s t : V} (P : G.Walk s t)
    (S : Finset I) (W : I → Set V) (F : I → (A ⊕ Bool) → ℕ) (c : A → ℝ)
    (hF : ∀ i ∈ S, (G.pathExtension s t).Augments (some '' W i) P.extensionBackbone (F i))
    (hcover : ∀ v, v ∈ P.vertices ∨ ∃ i ∈ S, v ∈ W i) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts = multisetCost c P.counts +
        ∑ i ∈ S, multisetCost (Sum.elim c (fun _ => 0)) (F i) := by
  obtain ⟨Q, hQ, hspan⟩ := G.complete_path_by_augmentations P S W F hF hcover
  refine ⟨Q, hspan, ?_⟩
  rw [hQ, multisetCost_add, multisetCost_sum]
  simp_rw [pathExtension_cost_restrict]

/-- The final cost identity in the path completion argument. The potential
correction follows from the produced spanning walk itself. -/
theorem complete_path_cost_potential [Fintype V] {s t : V} (P : G.Walk s t)
    (S : Finset I) (W : I → Set V) (F : I → (A ⊕ Bool) → ℕ)
    (c cy : A → ℝ) (π : V → ℝ)
    (hcy : ∀ a, cy a = c a + π (G.tail a) - π (G.head a))
    (hF : ∀ i ∈ S, (G.pathExtension s t).Augments (some '' W i) P.extensionBackbone (F i))
    (hcover : ∀ v, v ∈ P.vertices ∨ ∃ i ∈ S, v ∈ W i) :
    ∃ Q : G.Walk s t, (∀ v, v ∈ Q.vertices) ∧
      multisetCost c Q.counts = multisetCost cy P.counts +
        ∑ i ∈ S, multisetCost (Sum.elim cy (fun _ => 0)) (F i) - π s + π t := by
  obtain ⟨Q, hspan, hcost⟩ := G.complete_path_cost P S W F cy hF hcover
  refine ⟨Q, hspan, ?_⟩
  have hp := Walk.cost_potential G Q c π
  have heq : (fun a => c a + π (G.tail a) - π (G.head a)) = cy := (funext hcy).symm
  rw [heq] at hp
  linarith

end
end ATSP.Network
