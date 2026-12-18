import ATSP.Scalar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Pi

open scoped BigOperators

namespace ATSP

/-- Arcs have separate labels, allowing parallel arcs and retained boundary ports. -/
structure Network (V A : Type*) where
  tail : A → V
  head : A → V

namespace Network

variable {V A : Type*} [Fintype A] (G : Network V A)

noncomputable section
open Classical

def indegree {R : Type*} [AddCommMonoid R] (x : A → R) (v : V) : R :=
  ∑ a, if G.head a = v then x a else 0

def outdegree {R : Type*} [AddCommMonoid R] (x : A → R) (v : V) : R :=
  ∑ a, if G.tail a = v then x a else 0

def Balanced {R : Type*} [AddCommMonoid R] (x : A → R) : Prop :=
  ∀ v, G.indegree x v = G.outdegree x v

def enters (W : Set V) (a : A) : Prop := G.tail a ∉ W ∧ G.head a ∈ W

def incoming {R : Type*} [AddCommMonoid R] (x : A → R) (W : Set V) : R :=
  ∑ a, if G.enters W a then x a else 0

def cost (c : A → ℝ) (x : A → ℝ) : ℝ := ∑ a, c a * x a

def multisetCost (c : A → ℝ) (F : A → ℕ) : ℝ := cost c (fun a => F a)

def SubtourFeasible (x : A → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧ G.Balanced x ∧
    ∀ W : Set V, W.Nonempty → W ≠ Set.univ → 1 ≤ G.incoming x W

def directedReach (F : A → ℕ) : V → V → Prop :=
  Relation.ReflTransGen fun u v => ∃ a, 0 < F a ∧ G.tail a = u ∧ G.head a = v

def weakReach (F : A → ℕ) : V → V → Prop :=
  Relation.ReflTransGen fun u v => ∃ a, 0 < F a ∧
    (G.tail a = u ∧ G.head a = v ∨ G.head a = u ∧ G.tail a = v)

def touches (F : A → ℕ) (v : V) : Prop :=
  ∃ a, 0 < F a ∧ (G.tail a = v ∨ G.head a = v)

def inside (F : A → ℕ) (W : Set V) : Prop :=
  ∀ a, 0 < F a → G.tail a ∈ W ∧ G.head a ∈ W

/-- The root may stand alone when the backbone has no arcs. -/
structure Backbone where
  arcs : A → ℕ
  root : V
  balanced : G.Balanced arcs
  connected : ∀ v, G.touches arcs v → G.weakReach arcs root v

def Backbone.vertices (B : G.Backbone) : Set V := {v | v = B.root ∨ G.touches B.arcs v}

theorem balanced_add {F H : A → ℕ} (hF : G.Balanced F) (hH : G.Balanced H) :
    G.Balanced (F + H) := by
  intro v
  have split (endpoint : A → V) :
      (∑ a, if endpoint a = v then (F + H) a else 0) =
        (∑ a, if endpoint a = v then F a else 0) +
        (∑ a, if endpoint a = v then H a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : endpoint a = v <;> simp [h]
  unfold indegree outdegree
  rw [split, split]
  exact congrArg₂ (· + ·) (hF v) (hH v)

theorem multisetCost_add (c : A → ℝ) (F H : A → ℕ) :
    multisetCost c (F + H) = multisetCost c F + multisetCost c H := by
  unfold multisetCost cost
  simp_rw [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

theorem multisetCost_sum {I : Type*} (s : Finset I) (F : I → A → ℕ) (c : A → ℝ) :
    multisetCost c (∑ i ∈ s, F i) = ∑ i ∈ s, multisetCost c (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetCost, cost]
  | insert i s hi ih => simp [hi, multisetCost_add, ih]

theorem balanced_sum {I : Type*} (s : Finset I) (F : I → A → ℕ)
    (h : ∀ i ∈ s, G.Balanced (F i)) : G.Balanced (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Balanced, indegree, outdegree]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact G.balanced_add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [Fintype A] in
theorem inside_sum {I : Type*} (s : Finset I) (F : I → A → ℕ) (W : Set V)
    (h : ∀ i ∈ s, G.inside (F i) W) : G.inside (∑ i ∈ s, F i) W := by
  classical
  intro a ha
  by_contra hn
  have hz : ∀ i ∈ s, F i a = 0 := fun i hi => Nat.eq_zero_of_not_pos fun hpos => hn (h i hi a hpos)
  have hh : (∑ i ∈ s, F i) a = 0 := by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero hz
  omega

omit [Fintype A] in
theorem weakReach_mono {F H : A → ℕ} (h : ∀ a, F a ≤ H a) {u v : V}
    (huv : G.weakReach F u v) : G.weakReach H u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨a, ha, huv⟩ => ⟨a, ha.trans_le (h a), huv⟩) _ _ huv

/-- A directed segment from outside a part to inside it has a crossing arc.
The count is positive even when the segment revisits vertices. -/
theorem incoming_pos_of_reach {F : A → ℕ} {W : Set V} {u v : V}
    (hu : u ∉ W) (hv : v ∈ W) (h : G.directedReach F u v) :
    0 < G.incoming F W := by
  classical
  have hex : ∃ a, 0 < F a ∧ G.enters W a := by
    induction h with
    | refl => exact (hu hv).elim
    | @tail x y _ hstep ih =>
      by_cases hx : x ∈ W
      · exact ih hx
      · obtain ⟨a, ha, htail, hhead⟩ := hstep
        exact ⟨a, ha, htail ▸ hx, hhead ▸ hv⟩
  obtain ⟨a, ha, he⟩ := hex
  unfold incoming
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ _, ?_⟩
  simpa [he] using ha

theorem Backbone.add_inside {G : Network V A} (B : G.Backbone) {F : A → ℕ} {W : Set V}
    (hF : G.Balanced F) (hin : G.inside F W)
    (hspan : ∀ v ∈ W, G.weakReach (B.arcs + F) B.root v) :
    ∃ B' : G.Backbone, B'.root = B.root ∧ B'.arcs = B.arcs + F ∧ W ⊆ B'.vertices := by
  have hc (v : V) (hv : G.touches (B.arcs + F) v) : G.weakReach (B.arcs + F) B.root v := by
    obtain ⟨a, ha, hv⟩ := hv
    by_cases h : 0 < B.arcs a
    · exact G.weakReach_mono (fun a => Nat.le_add_right ..) (B.connected v ⟨a, h, hv⟩)
    · have hf : 0 < F a := by
        change 0 < B.arcs a + F a at ha
        omega
      exact hspan v (hv.elim (fun h => h ▸ (hin a hf).1) (fun h => h ▸ (hin a hf).2))
  refine ⟨⟨B.arcs + F, B.root, G.balanced_add B.balanced hF, hc⟩, rfl, rfl, ?_⟩
  intro v hv
  have hr := hspan v hv
  unfold weakReach at hr
  cases hr with
  | refl => exact Or.inl rfl
  | tail _ hlast =>
    obtain ⟨a, ha, hh⟩ := hlast
    exact Or.inr ⟨a, ha, hh.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩

end
end Network
end ATSP
