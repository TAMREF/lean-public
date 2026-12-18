import DirectedSteiner.Lower.LayerPaths

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}
    {y : Moments X T}

set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

omit [Fintype X] in
private theorem edge_number (r : X) (w : List X) :
    (edges r w).card ≤ w.length := by
  induction w with
  | nil => simp [edges]
  | cons v p ih =>
    rw [edges,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

omit [Fintype X] [Fintype T] in
private theorem edge_valid {w : List X} {v : X} :
    G.Valid (edges G.root (v::w)) ↔
      G.Valid (edges G.root w) ∧ G.link (atEnd G.root w) v := by
  rw [edges]
  constructor
  · intro h
    exact ⟨h.subset (subset_insert _ _),h (mem_insert_self _ _)⟩
  · rintro ⟨h,hv⟩ x x' he
    rcases mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hv
    · exact h he

omit [Fintype X] [Fintype T] in
private theorem edge_rank {w : List X} (hw : G.Valid (edges G.root w)) :
    G.rank (atEnd G.root w) = w.length := by
  induction w with
  | nil => exact G.start
  | cons v p ih =>
    obtain ⟨hp,hv⟩ := edge_valid.mp hw
    exact (G.up hv).trans (congrArg (· + 1) (ih hp))

omit [Fintype X] in
private theorem routed_value {w : List X} (hw : G.Valid (edges G.root w)) (t : T) :
    routed G y w (G.term t) = mixed y t ∅ (edges G.root w) := by
  have hex : ∃ t', G.term t' = G.term t := ⟨t,rfl⟩
  rw [routed,ite_eq_left hw,dite_eq_left hex,G.term.injective hex.choose_spec]

omit [Fintype X] in
private theorem routed_zero {x : X} (hx : ¬ ∃ t, G.term t = x) (w : List X) :
    routed G y w x = 0 := by simp [routed,hx]

private theorem via_prefix {w : List X} (hw : G.Valid (edges G.root w)) {t : T}
    (hh : 0 < G.height) (h : Lifted G t (mixed y t)) :
    routed G y w (G.term t) = forwards G t (mixed y t) (G.height - w.length)
      (atEnd G.root w) (edges G.root w) := by
  rw [routed_value hw]
  cases w with
  | nil => exact h.unit.trans (h.delivered hh).symm
  | cons v w =>
    rw [← edge_rank hw]
    symm
    apply h.descendant
    · rw [edge_rank hw]
      exact edge_number ..
    · exact ⟨(atEnd G.root w,v),mem_filter.mpr ⟨G.mem_arcs.mpr (edge_valid.mp hw).2,rfl⟩,
        mem_insert_self _ _⟩

omit [Fintype T] in
private theorem outgoing_sum (u : X) (f : X × X → ℝ) :
    ∑ e ∈ outgoing G u, f e = ∑ v : X, if G.link u v then f (u,v) else 0 := by
  rw [outgoing,sum_filter,Layered.arcs,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single u]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem mass_add {w : List X} (hlen : w.length < G.height)
    (hh : 0 < G.height) (h : ∀ t, Lifted G t (mixed y t)) :
    routed G y w = ∑ v : X, routed G y (v::w) := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : ∃ t, G.term t = x
  · obtain ⟨t,rfl⟩ := hx
    by_cases hw : G.Valid (edges G.root w)
    · rw [via_prefix hw hh (h t),
        show G.height - w.length = (G.height - (w.length+1))+1 by omega,
        forwards,outgoing_sum]
      apply sum_congr rfl
      intro v _
      by_cases hv : G.link (atEnd G.root w) v
      · rw [ite_eq_left hv,via_prefix (edge_valid.mpr ⟨hw,hv⟩) hh (h t)]
        rfl
      · have hn : ¬G.Valid (edges G.root (v::w)) := fun hh => hv (edge_valid.mp hh).2
        rw [ite_eq_right hv,routed,ite_eq_right hn]
    · have hn (v : X) : ¬G.Valid (edges G.root (v::w)) := fun hh => hw (edge_valid.mp hh).1
      simp [routed,hw,hn]
  · simp only [routed_zero hx,sum_const_zero]

private theorem end_mass {w : List X} {x : X} (he : w.length = G.height)
    (hx : x ≠ atEnd G.root w) (hh : 0 < G.height) (h : ∀ t, Lifted G t (mixed y t)) :
    routed G y w x = 0 := by
  by_cases ht : ∃ t, G.term t = x
  · obtain ⟨t,rfl⟩ := ht
    by_cases hw : G.Valid (edges G.root w)
    · rw [via_prefix hw hh (h t),he,Nat.sub_self,forwards,ite_eq_right (Ne.symm hx)]
    · simp [routed,hw]
  · exact routed_zero ht w

omit [Fintype X] [Fintype T] in
private theorem selected_value (t : T) {w : List X} (hw : G.Valid (edges G.root w)) :
    selected G y w = mixed y t (edges G.root w) ∅ := by simp [selected,hw,mixed]

private theorem out_bounds (t₀ : T) (h : ∀ t, Lifted G t (mixed y t))
    (w : List X) (hw : w.length ≤ G.height) :
    0 ≤ selected G y w ∧ ∀ x, 0 ≤ routed G y w x ∧ routed G y w x ≤ selected G y w := by
  by_cases hv : G.Valid (edges G.root w)
  · have hc := (edge_number G.root w).trans hw
    have hs : 0 ≤ selected G y w := by
      rw [selected_value t₀ hv]
      exact (h t₀).pos _ _ (by rw [card_empty]; omega)
    refine ⟨hs,?_⟩
    intro x
    by_cases hx : ∃ t, G.term t = x
    · obtain ⟨t,rfl⟩ := hx
      rw [routed_value hv,selected_value t hv]
      exact (h t).domination (G.valid_iff.mp hv) hc
    · rw [routed_zero hx]
      exact ⟨le_rfl,hs⟩
  · simp [selected,routed,hv]

omit [Fintype T] in
private theorem selected_child {w : List X} (hlen : w.length < G.height)
    (t : T) (h : Lifted G t (mixed y t)) (v : X) :
    selected G y (v::w) ≤ selected G y w := by
  have hcard := edge_number G.root w
  by_cases hw : G.Valid (edges G.root w)
  · rw [selected_value t hw]
    by_cases hv : G.Valid (edges G.root (v::w))
    · rw [selected_value t hv,edges]
      exact h.cap _ _ (by rw [card_empty]; omega) _ (G.mem_arcs.mpr (edge_valid.mp hv).2)
    · rw [selected,ite_eq_right hv]
      exact h.pos _ _ (by rw [card_empty]; omega)
  · have hn : ¬G.Valid (edges G.root (v::w)) := fun hh => hw (edge_valid.mp hh).1
    simp [selected,hw,hn]

theorem path_allocation (ht : 0 < Fintype.card T) (hh : 0 < G.height)
    (h : ∀ t, Lifted G t (mixed y t)) :
    (allocation G y).Rules (net G) G.height ∧ (allocation G y).Live (net G) G.height ∧
    ∀ w : List X, w.length ≤ G.height → (allocation G y).cap w ≤ selected G y w := by
  obtain ⟨t₀⟩ := Fintype.card_pos_iff.mp ht
  have hnil : G.Valid (edges G.root []) := by simp [edges,Layered.Valid]
  have hcap (w : List X) (hw : w.length ≤ G.height) :
      (allocation G y).cap w ≤ selected G y w := by
    simp only [allocation]
    split
    · exact ((out_bounds t₀ h w hw).2 _).2
    · exact le_rfl
  refine ⟨?_,?_,hcap⟩
  · constructor
    · simp only [allocation,List.length_nil,ite_eq_right hh.ne,selected_value t₀ hnil,edges]
      exact (h t₀).unit
    · intro x hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      simp only [allocation,routed_value hnil]
      exact (h t).unit
    · intro w hw
      obtain ⟨hs,hm⟩ := out_bounds t₀ h w hw
      simp only [allocation]
      split
      · rename_i he
        refine ⟨(hm _).1,fun x => ⟨(hm x).1,?_⟩⟩
        by_cases hx : x = atEnd G.root w
        · exact le_of_eq (congrArg _ hx)
        · rw [end_mass he hx hh h]
          exact (hm _).1
      · exact ⟨hs,hm⟩
    · intro w hw v
      apply (hcap (v::w) (by simp; omega)).trans
      simp only [allocation,ite_eq_right hw.ne]
      exact selected_child hw t₀ (h t₀) v
    · intro w hw
      exact mass_add hw hh h
    · intro w he x
      change routed G y w x = if x = atEnd G.root w then _ else _
      simp only [allocation,ite_eq_left he]
      split
      · rename_i hx
        rw [hx]
      · rename_i hx
        exact end_mass he hx hh h
    · intro w _ x hx
      apply routed_zero
      rintro ⟨t,rfl⟩
      exact hx (mem_image.mpr ⟨t,mem_univ _,rfl⟩)
  · intro i hi w hw hp
    have hlen := in_words.mp hw
    have hv : G.Valid (edges G.root w) := by
      by_contra hn
      have ha := hp.trans_le (hcap w (by omega))
      simp [selected,hn] at ha
    cases w with
    | nil => simp at hlen
    | cons v w =>
      exact .step .root (G.mem_arcs.mpr (edge_valid.mp hv).2)

end DirectedSteiner.Lower.Flow
