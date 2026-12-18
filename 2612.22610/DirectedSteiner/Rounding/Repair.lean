import DirectedSteiner.Rounding.Conservation

/-! Repair flows can share the entire capacity of an arc. Each label
can be repaired individually for at most the projected objective. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


variable {V I : Type}

theorem Cost.gather (c : Cost V) (A : Finset I) (f : I → Arcs V) :
    c.bill (A.biUnion f) ≤ ∑ i ∈ A, c.bill (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [Cost.bill]
  | @insert i A hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (c.union _ _).trans (add_le_add le_rfl ih)

namespace Net
variable {G : Net V} {x : Vector V}

structure Base (G : Net V) (x : Vector V) : Prop where
  bounds : ∀ e ∈ G.arcs, 0 ≤ x e ∧ x e ≤ 1
  repairs : ∀ t ∈ G.terminals, ∃ y, G.Flow G.root t 1 y ∧ ∀ e ∈ G.arcs, y e ≤ x e

theorem base_of_tree [Fintype V] {A : Arcs V} (h : G.Feasible A) : G.Base (incidence A) := by
  refine ⟨fun e _ => by simp only [incidence]; split <;> norm_num,?_⟩
  intro t ht
  obtain ⟨y,hy,he⟩ := unit_flow h.1 (h.2 t ht)
  exact ⟨y,hy,fun e _ => he e⟩

theorem Base.feasible (h : G.Base x) : G.Feasible G.arcs := by
  refine ⟨Subset.refl _,?_⟩
  intro t ht
  obtain ⟨_,hy,_⟩ := h.repairs t ht
  exact hy.reachable one_pos

theorem Base.objective (h : G.Base x) (c : Cost V) : 0 ≤ c.value x G.arcs :=
  sum_nonneg (fun e he => mul_nonneg (c.pos _) (h.bounds e he).1)

theorem Base.shortcut (h : G.Base x) (c : Cost V) {t : V} (ht : t ∈ G.terminals) :
    G.dist c G.root t ≤ c.value x G.arcs := by
  obtain ⟨y,hy,he⟩ := h.repairs t ht
  have hm := hy.cost c
  rw [one_mul] at hm
  exact hm.trans (sum_le_sum (fun e he' => mul_le_mul_of_nonneg_left (he _ he') (c.pos e)))

def repair (G : Net V) (c : Cost V) (S : Finset V) := S.biUnion (G.route c G.root)

theorem repair_bill (G : Net V) (c : Cost V) (S : Finset V) :
    c.bill (G.repair c S) ≤ ∑ t ∈ S, G.dist c G.root t := c.gather _ _

theorem repair_valid (G : Net V) (c : Cost V) (S : Finset V) : G.repair c S ⊆ G.arcs :=
  biUnion_subset.mpr (fun _ _ => G.valid_route c _ _)

theorem repair_reaches (hg : G.Feasible G.arcs) (c : Cost V) {S : Finset V}
    (hs : S ⊆ G.terminals) (t : V) (ht : t ∈ S) : Reach G.root (G.repair c S) t :=
  (G.route_spec c _ _ (hg.2 t (hs ht))).2.1.mono (subset_biUnion_of_mem _ ht)

end Net
end DirectedSteiner.Rounding
