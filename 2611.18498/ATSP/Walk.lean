import ATSP.Network
import Mathlib.Algebra.BigOperators.Pi

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type*} (G : Network V A)

/-- Walks store arc labels, so repeated arcs and parallel arcs are distinguished. -/
inductive Walk : V → V → Type _
  | nil (v : V) : Walk v v
  | cons (a : A) {v : V} : Walk (G.head a) v → Walk (G.tail a) v

namespace Walk

variable {G} {u v w : V}

def append : {u v : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, .nil _, Q => Q
  | _, _, .cons a P, Q => .cons a (P.append Q)

def vertices : {u v : V} → G.Walk u v → Set V
  | _, _, .nil u => {u}
  | _, _, .cons a P => insert (G.tail a) P.vertices

def arcs : {u v : V} → G.Walk u v → List A
  | _, _, .nil _ => []
  | _, _, .cons a P => a :: P.arcs

@[simp] theorem start_mem (P : G.Walk u v) : u ∈ P.vertices := by
  cases P with
  | nil => rfl
  | cons _ _ => exact Or.inl rfl

@[simp] theorem end_mem (P : G.Walk u v) : v ∈ P.vertices := by
  induction P with
  | nil => simp [vertices]
  | cons a P ih => exact Or.inr ih

theorem arcs_append (P : G.Walk u v) (Q : G.Walk v w) :
    (P.append Q).arcs = P.arcs ++ Q.arcs := by
  induction P with
  | nil => rfl
  | cons a P ih => simp [append, arcs, ih]

theorem vertices_append (P : G.Walk u v) (Q : G.Walk v w) :
    (P.append Q).vertices = P.vertices ∪ Q.vertices := by
  induction P with
  | nil => exact (Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr Q.start_mem)).symm
  | cons a P ih => simp [append, vertices, ih, Set.insert_union]

theorem endpoints_mem (P : G.Walk u v) {a : A} (ha : a ∈ P.arcs) :
    G.tail a ∈ P.vertices ∧ G.head a ∈ P.vertices := by
  induction P with
  | nil => simp [arcs] at ha
  | cons b P ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨Or.inl rfl, Or.inr P.start_mem⟩
    · exact ⟨Or.inr (ih ha).1, Or.inr (ih ha).2⟩

noncomputable def counts (P : G.Walk u v) : A → ℕ := by
  classical
  exact fun a => P.arcs.count a

theorem vertices_subset (P : G.Walk u v) {W : Set V} (h : v ∈ W)
    (arcs_in : ∀ a ∈ P.arcs, G.tail a ∈ W) : P.vertices ⊆ W := by
  induction P with
  | nil =>
    intro z hz
    have heq : z = _ := hz
    exact heq ▸ h
  | cons a P ih =>
    intro z hz
    rcases hz with heq | hz
    · exact heq ▸ arcs_in a (List.mem_cons_self ..)
    · exact ih h (fun b hb => arcs_in b (List.mem_cons_of_mem _ hb)) hz

/-- A walk ending inside a set must enter it after any outside visit. -/
theorem has_entering_arc (P : G.Walk u v) {S : Set V} (hv : v ∈ S)
    (hout : (P.vertices \ S).Nonempty) : ∃ a ∈ P.arcs, G.enters S a := by
  induction P with
  | nil =>
    obtain ⟨z, hz, hn⟩ := hout
    have heq : z = _ := hz
    exact (hn (heq ▸ hv)).elim
  | cons a P ih =>
    obtain ⟨z, hz, hn⟩ := hout
    rcases hz with heq | hz
    · by_cases hh : G.head a ∈ S
      · exact ⟨a, List.mem_cons_self .., heq ▸ hn, hh⟩
      · obtain ⟨b, hb, henter⟩ := ih hv ⟨G.head a, P.start_mem, hh⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, henter⟩
    · obtain ⟨b, hb, henter⟩ := ih hv ⟨z, hz, hn⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, henter⟩

theorem counts_append (P : G.Walk u v) (Q : G.Walk v w) :
    (P.append Q).counts = P.counts + Q.counts := by
  classical
  funext a
  simp [counts, arcs_append, List.count_append]

theorem counts_pos (P : G.Walk u v) (a : A) : 0 < P.counts a ↔ a ∈ P.arcs := by
  classical
  exact List.count_pos_iff

theorem inside (P : G.Walk u v) {W : Set V} (h : P.vertices ⊆ W) :
    G.inside P.counts W := fun a ha =>
  let he := P.endpoints_mem ((P.counts_pos a).1 ha)
  ⟨h he.1, h he.2⟩

theorem weakReach_of_counts_le (P : G.Walk u v) {F : A → ℕ}
    (h : ∀ a, P.counts a ≤ F a) {z : V} (hz : z ∈ P.vertices) :
    G.weakReach F u z := by
  induction P with
  | nil =>
    have : z = _ := hz
    subst z
    exact .refl
  | cons a P ih =>
    rcases hz with hEq | hmem
    · subst z
      exact .refl
    · have hpos : 0 < F a :=
        ((Walk.cons a P).counts_pos a).2 (List.mem_cons_self ..) |>.trans_le (h a)
      have hs : G.weakReach F (G.tail a) (G.head a) :=
        Relation.ReflTransGen.single ⟨a, hpos, Or.inl ⟨rfl, rfl⟩⟩
      apply hs.trans (ih ?_ hmem)
      intro b
      apply le_trans _ (h b)
      classical
      simp [counts, arcs, List.count_cons]

theorem exists_of_directedReach {F : A → ℕ} (h : G.directedReach F u v) :
    ∃ P : G.Walk u v, ∀ a ∈ P.arcs, 0 < F a := by
  induction h with
  | refl => exact ⟨.nil _, by simp [arcs]⟩
  | tail _ hlast ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨a, ha, rfl, rfl⟩ := hlast
    refine ⟨P.append (.cons a (.nil _)), ?_⟩
    intro b hb
    rw [arcs_append] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hP b hb
    · simp only [arcs, List.mem_singleton] at hb
      exact hb ▸ ha

section Degree

variable [Fintype A]

private theorem sum_endpoint_counts (a : A) (P : G.Walk (G.head a) v) (endpt : A → V) (z : V) :
    (∑ b, if endpt b = z then (Walk.cons a P).counts b else 0) =
      (if endpt a = z then 1 else 0) + (∑ b, if endpt b = z then P.counts b else 0) := by
  classical
  have hs (b : A) :
      (if endpt b = z then (Walk.cons a P).counts b else 0) =
        (if b = a then (if endpt a = z then 1 else 0) else 0) +
          (if endpt b = z then P.counts b else 0) := by
    by_cases h : b = a
    · subst b
      by_cases he : endpt a = z <;> simp [counts, arcs, he, Nat.add_comm]
    · by_cases he : endpt b = z
      · simp [counts, arcs, h, Ne.symm h, he]
      · simp [he, h]
  simp_rw [hs, Finset.sum_add_distrib]
  simp

theorem degree_identity (P : G.Walk u v) (z : V) :
    G.indegree P.counts z + (if z = u then 1 else 0) =
      G.outdegree P.counts z + (if z = v then 1 else 0) := by
  classical
  induction P with
  | nil => simp [indegree, outdegree, counts, arcs]
  | cons a P ih =>
    unfold indegree outdegree at *
    rw [sum_endpoint_counts, sum_endpoint_counts]
    simp_rw [eq_comm (a := z)] at *
    omega

theorem balanced (P : G.Walk u u) : G.Balanced P.counts := by
  intro z
  exact Nat.add_right_cancel (P.degree_identity z)

end Degree
end Walk
end ATSP.Network

namespace ATSP.Network

open scoped BigOperators

variable {V A I : Type*} [Fintype A] (G : Network V A)

omit [Fintype A] in
theorem sum_arcs_le {s : Finset I} {F : I → A → ℕ} {i : I} (hi : i ∈ s) (a : A) :
    F i a ≤ (∑ j ∈ s, F j) a := by
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun j => F j a) (fun _ _ => Nat.zero_le _) hi

/-- A family of round trips supplies a balanced spanning multiset inside
the region, including the case of a singleton with no arcs. -/
theorem zero_cost_spanning {W : Finset V} {root : V} {c : A → ℝ}
    (walks : ∀ v ∈ W, ∃ (P : G.Walk root v) (Q : G.Walk v root),
      P.vertices ⊆ (↑W : Set V) ∧ Q.vertices ⊆ (↑W : Set V))
    (hzero : ∀ a, G.tail a ∈ W → G.head a ∈ W → c a = 0) :
    ∃ F : A → ℕ, G.Balanced F ∧ G.inside F (↑W : Set V) ∧
      (∀ v ∈ W, G.weakReach F root v) ∧ multisetCost c F = 0 := by
  classical
  choose P Q hPQ using walks
  let trip (v : V) (hv : v ∈ W) := (P v hv).append (Q v hv)
  let Fv (v : V) : A → ℕ := if hv : v ∈ W then (trip v hv).counts else 0
  have hv (v : V) (h : v ∈ W) : Fv v = (trip v h).counts := dif_pos h
  let F : A → ℕ := ∑ v ∈ W, Fv v
  have hin : G.inside F (↑W : Set V) :=
    G.inside_sum W Fv _ fun v h => by
      rw [hv v h]
      apply Walk.inside
      rw [show (trip v h).vertices = (P v h).vertices ∪ (Q v h).vertices from
        Walk.vertices_append ..]
      exact Set.union_subset (hPQ v h).1 (hPQ v h).2
  refine ⟨F, G.balanced_sum W Fv (fun v h => hv v h ▸ (trip v h).balanced), hin, ?_, ?_⟩
  · intro v h
    have hle a : (trip v h).counts a ≤ F a := hv v h ▸ sum_arcs_le h a
    exact (trip v h).weakReach_of_counts_le hle (by
      rw [show (trip v h).vertices = (P v h).vertices ∪ (Q v h).vertices from
        Walk.vertices_append ..]
      exact Or.inl (P v h).end_mem)
  · unfold multisetCost cost
    apply Finset.sum_eq_zero
    intro a _
    by_cases hp : 0 < F a
    · rw [hzero a (hin a hp).1 (hin a hp).2, zero_mul]
    · have hz : F a = 0 := Nat.eq_zero_of_not_pos hp
      simp [hz]

end ATSP.Network
