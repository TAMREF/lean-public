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

omit [Fintype T] in
private theorem edge_split (u : X) (f : X × X → ℝ) :
    (∑ v : X, if G.link u v then f (u,v) else 0) =
      ∑ e ∈ G.arcs, if u = e.1 then f e else 0 := by
  rw [Layered.arcs,sum_filter,Fintype.sum_prod_type]
  symm
  rw [sum_eq_single u]
  · simp
  · intro w _ h
    simp [Ne.symm h]
  · simp

omit [Fintype T] in
private theorem valid_step (p : List X) (v : X) :
    G.Valid (edges G.root (v::p)) ↔ G.link (atEnd G.root p) v ∧ G.Valid (edges G.root p) := by
  rw [edges,G.valid_iff,insert_subset_iff,G.mem_arcs,← G.valid_iff]

omit [Fintype X] [Fintype T] in
private theorem at_layer {w : List X} (h : G.Valid (edges G.root w)) :
    G.rank (atEnd G.root w) = w.length := by
  induction w with
  | nil => exact G.start
  | cons v w ih =>
    have hl := h (mem_insert_self (atEnd G.root w,v) (edges G.root w))
    have hv := h.subset (subset_insert (atEnd G.root w,v) (edges G.root w))
    rw [atEnd,G.up hl,ih hv,List.length_cons]

omit [Fintype T] in
private theorem prefix_cost (t : T) (i : ℕ) (v : X) (A : Finset (X × X)) :
    (∑ w ∈ words X i, if G.Valid (edges G.root w) ∧ atEnd G.root w = v then
      mixed y t (edges G.root w ∪ A) ∅ else 0) = backwards G (mixed y t) i v A := by
  induction i generalizing v A with
  | zero => simp [words,edges,atEnd,Layered.Valid,backwards,eq_comm]
  | succ i ih =>
    rw [sum_layer,backwards]
    simp_rw [← ih]
    rw [sum_comm (s:=incoming G v)]
    refine sum_congr rfl ?_
    intro w _
    let u := atEnd G.root w
    let R := edges G.root w
    let f (e : X × X) := if G.Valid R ∧ e.2 = v then mixed y t (insert e R ∪ A) ∅ else 0
    apply Eq.trans _ ((edge_split (G:=G) u f).trans ?_)
    · refine sum_congr rfl ?_
      intro z _
      rw [valid_step,atEnd,edges]
      unfold f u R
      split_ifs <;> tauto
    · rw [incoming,sum_filter]
      refine sum_congr rfl ?_
      intro e _
      unfold f R u
      rw [union_insert,insert_union]
      split_ifs <;> tauto

omit [Fintype T] in
private theorem zero_other (t : T) {i : ℕ} (v : X) (hi : i ≠ G.rank v) (A : Finset (X × X)) :
    backwards G (mixed y t) i v A = 0 := by
  rw [← prefix_cost]
  apply sum_eq_zero
  intro w hw
  apply ite_eq_right
  rintro ⟨h,rfl⟩
  exact hi ((in_words.mp hw).symm.trans (at_layer h).symm)

private theorem charge_word (a : Allocation X) (ha : a.Rules (net G) G.height)
    (hc : ∀ w : List X, w.length ≤ G.height → a.cap w ≤ selected G y w)
    (c : Cost X) (t : T) (w : List X) (hw : w.length < G.height) :
    (∑ v : X, a.cap (v::w) * Allocation.delta (net G) c (v::w)) ≤
    ∑ e ∈ G.arcs, c.val e *
      (if G.Valid (edges G.root w) ∧ atEnd G.root w = e.1 then
        mixed y t (edges G.root w ∪ {e}) ∅ else 0) := by
  let u := atEnd G.root w
  let R := edges G.root w
  let f (e : X × X) := if G.Valid R then c.val e * mixed y t (R ∪ {e}) ∅ else 0
  apply le_trans _ ((edge_split (G:=G) u f).trans ?_).le
  · apply sum_le_sum
    intro v _
    have hw' : (v::w).length ≤ G.height := hw
    have hd : Allocation.delta (net G) c (v::w) = (net G).dist c u v := rfl
    have h₀ := (ha.bounds _ hw').1
    have h₁ := hc _ hw'
    rw [hd]
    rw [selected,valid_step] at h₁
    by_cases he : G.link u v ∧ G.Valid R
    · have hcost := (net G).step c u (u,v) (G.mem_arcs.mpr he.1)
      change (net G).dist c u v - (net G).dist c u u ≤ c.val (u,v) at hcost
      rw [Net.self,sub_zero] at hcost
      show _ ≤ if G.link u v then f (u,v) else 0
      rw [ite_eq_left he.1]
      unfold f
      rw [ite_eq_left he.2,mul_comm (c.val (u,v))]
      apply (mul_le_mul_of_nonneg_left hcost h₀).trans
      apply mul_le_mul_of_nonneg_right _ (c.pos _)
      rw [ite_eq_left he] at h₁
      simpa only [edges,mixed,union_singleton,image_empty,union_empty] using h₁
    · rw [ite_eq_right he] at h₁
      rw [le_antisymm h₁ h₀,zero_mul]
      unfold f
      split_ifs <;> first | exact le_rfl | tauto
  · apply sum_congr rfl
    intro e _
    unfold f u R
    split_ifs <;> first | rfl | exact (mul_zero _).symm | tauto

theorem path_budget (ht : 0 < Fintype.card T) (h : ∀ t, Lifted G t (mixed y t))
    (a : Allocation X) (ha : a.Rules (net G) G.height)
    (hc : ∀ w : List X, w.length ≤ G.height → a.cap w ≤ selected G y w)
    (c : Cost X) :
    a.phi (net G) c G.height 1 ≤ bill G y c.val := by
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp ht
  have layer (i : ℕ) (hi : i < G.height) :
      a.layer (net G) c i ≤ ∑ e ∈ G.arcs, c.val e * backwards G (mixed y t) i e.1 {e} := by
    unfold Allocation.layer
    rw [sum_layer]
    simp_rw [← prefix_cost,mul_sum]
    rw [sum_comm (s:=G.arcs)]
    apply sum_le_sum
    intro w hw
    exact charge_word a ha hc c t w ((in_words.mp hw).trans_lt hi)
  rw [Allocation.phi,bill]
  simp only [Allocation.price,ite_self,one_mul]
  apply (sum_le_sum (fun i hi => layer i (mem_range.mp hi))).trans
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  rw [← mul_sum,sum_eq_single (G.rank e.1)]
  · apply mul_le_mul_of_nonneg_left _ (c.pos _)
    simpa only [mixed,image_singleton,image_empty,union_empty] using (h t).congestion he
  · exact fun i _ hi => zero_other t _ hi _
  · intro hn
    have hup : G.rank e.2 = G.rank e.1 + 1 := G.up (G.mem_arcs.mp he)
    exact (hn (mem_range.mpr (hup.ge.trans (G.last e.2)))).elim

end DirectedSteiner.Lower.Flow
