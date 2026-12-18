import DirectedSteiner.Lower.PathCosts
import DirectedSteiner.Lower.PathBudget
import DirectedSteiner.Lower.PathAllocation

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 16000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

omit [Fintype T] in
private theorem rank_or_same {u v : X} {A : Finset (X × X)}
    (h : Reach u A v) (ha : A ⊆ G.arcs) : u = v ∨ G.rank u < G.rank v := by
  induction h with
  | root => exact Or.inl rfl
  | @step x y _ e ih =>
    have hup := G.up (G.mem_arcs.mp (ha e))
    right
    rcases ih with rfl|h <;> omega

private theorem edge_distance (u v : X) (c : Cost X) (he : (u,v) ∈ G.arcs) :
    (net G).dist c u v = c.val (u,v) := by
  have he' : (u,v) ∈ (net G).arcs := he
  have upper := (net G).step c u (u,v) he'
  change (net G).dist c u v - (net G).dist c u u ≤ c.val (u,v) at upper
  rw [Net.self,sub_zero] at upper
  apply le_antisymm upper
  obtain ⟨hs,hr,_⟩ := (net G).route_spec c u v (.step .root he')
  have hup := G.up (G.mem_arcs.mp he)
  obtain ⟨x,hx,hy⟩ := hr.last (by intro h; rw [h] at hup; omega)
  have hx' := G.up (G.mem_arcs.mp (hs hy))
  have eq : u = x := (rank_or_same (G:=G) hx hs).resolve_right (by omega)
  subst x
  exact single_le_sum (fun e _ => c.pos e) hy

theorem path_cost_identity {a : Allocation X} (h : supported G a) (c : Cost X) :
    a.phi (net G) c G.height 1 = ∑ e ∈ G.arcs, c.val e * pathCharge G a e := by
  unfold Allocation.phi Allocation.layer pathCharge
  simp only [Allocation.price,ite_self,one_mul,mul_sum]
  rw [sum_comm (s:=G.arcs)]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_comm (s:=G.arcs)]
  refine sum_congr rfl ?_
  intro w hw
  let e := (fromEnd G.root w,atEnd G.root w)
  by_cases he : e ∈ G.arcs
  · rw [sum_eq_single e]
    · change a.cap w * (net G).dist c e.1 e.2 = c.val e * (if e = e then a.cap w else 0)
      rw [ite_eq_left rfl,edge_distance _ _ c he,mul_comm]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj),mul_zero]
    · exact fun hn => (hn he).elim
  · rw [h i (mem_range.mp hi) w hw he,zero_mul]
    simp

theorem dual_charge (ht : 0 < Fintype.card T) (hh : 0 < G.height)
    {y : Moments X T} (h : ∀ t, Lifted G t (mixed y t)) :
    supported G (allocation G y) ∧ ∀ e ∈ G.arcs,
      pathCharge G (allocation G y) e ≤ y {(none,e)} := by
  obtain ⟨ha,_,hc⟩ := path_allocation ht hh h
  have hs : supported G (allocation G y) := by
    intro i hi w hw he
    have hlen : w.length ≤ G.height := (in_words.mp hw).trans_le hi
    have hbad : ¬ G.Valid (edges G.root w) := by
      intro hv
      apply he
      apply G.valid_iff.mp hv
      cases w with
      | nil => simp [in_words] at hw
      | cons v w => exact mem_insert_self _ _
    apply le_antisymm _ (ha.bounds w hlen).1
    exact (hc w hlen).trans_eq (ite_eq_right hbad)
  refine ⟨hs,?_⟩
  intro e he
  let c : Cost X := ⟨fun f => if f = e then 1 else 0,fun _ => by split <;> norm_num⟩
  have hb := path_budget ht h _ ha hc c
  rw [path_cost_identity hs,bill] at hb
  simpa [c,ite_mul,he] using hb

end DirectedSteiner.Lower.Flow
