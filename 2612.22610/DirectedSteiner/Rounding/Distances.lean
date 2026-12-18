import DirectedSteiner.Rounding.Relax

/-! Capped directed distances. An unreachable endpoint is assigned the
cost of the entire graph so every potential is finite. Positive flows
will certify reachability separately. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Net
variable {V : Type} (G : Net V) (c : Cost V) (u v : V)

theorem reachable_iff : Reach u G.arcs v ↔ (G.table c u G.arcs.card v).Nonempty := by
  refine ⟨G.found c u v,?_⟩
  rintro ⟨A,ha⟩
  obtain ⟨hs,hr⟩ := G.table_path c u ha
  exact hr.mono hs

def route :=
  if h : Reach u G.arcs v then (G.found c u v h).choose else G.arcs

def dist := c.bill (G.route c u v)

theorem route_spec (h : Reach u G.arcs v) :
    G.route c u v ⊆ G.arcs ∧ Reach u (G.route c u v) v ∧
      ∀ A, A ⊆ G.arcs → Reach u A v → G.dist c u v ≤ c.bill A := by
  have hm : G.route c u v ∈ G.table c u G.arcs.card v := by
    rw [route,dite_eq_left h]
    exact (G.found c u v h).choose_spec
  obtain ⟨hs,hr⟩ := G.table_path c u hm
  refine ⟨hs,hr,fun A ha he => ?_⟩
  obtain ⟨B,hb,hc⟩ := G.best_path c u ha he (card_le_card ha)
  rw [dist,card_le_one.mp (G.sparse c u _ _) _ hm _ hb]
  exact hc

theorem valid_route : G.route c u v ⊆ G.arcs := by
  by_cases h : Reach u G.arcs v
  · exact (G.route_spec c u v h).1
  · rw [route,dite_eq_right h]

theorem distance_bound {A : Arcs V} (ha : A ⊆ G.arcs) (hv : Reach u A v) :
    G.dist c u v ≤ c.bill A := (G.route_spec c u v (hv.mono ha)).2.2 A ha hv

theorem distance_pos : 0 ≤ G.dist c u v := c.nonneg _

@[simp] theorem self : G.dist c u u = 0 :=
  le_antisymm ((G.distance_bound c u u (empty_subset _) .root).trans_eq (by simp [Cost.bill]))
    (G.distance_pos c u u)

theorem step (e : V × V) (he : e ∈ G.arcs) :
    G.dist c u e.2 - G.dist c u e.1 ≤ c.val e := by
  rw [sub_le_iff_le_add]
  by_cases hx : Reach u G.arcs e.1
  · obtain ⟨ha,hr,_⟩ := G.route_spec c u _ hx
    exact (G.distance_bound c u _ (insert_subset he ha)
      (.step (hr.mono (subset_insert ..)) (mem_insert_self ..))).trans (c.insert_le e _)
  · have hd : G.dist c u e.1 = c.bill G.arcs := by rw [dist,route,dite_eq_right hx]
    rw [hd]
    exact (c.mono (G.valid_route c u e.2)).trans (le_add_of_nonneg_left (c.pos _))

end Net
end DirectedSteiner.Rounding
