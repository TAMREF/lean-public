import DirectedSteiner.Lower.PathCosts
import DirectedSteiner.Rounding.Rounds
import Mathlib.Data.Nat.Log

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X T)

def layerRatio : ℝ := ((G.height:ℝ)+1)*((Nat.clog 2 (Fintype.card T):ℝ)+1)+1

def recover (a : Allocation X) (c : Cost X) :=
  rounded (net G) c (G.height+1) (fun _ => a.experiment (net G) c G.height)
    (Nat.clog 2 (Fintype.card T)+1)

variable {G}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

omit [Fintype X] in
private theorem distance_triangle (N : Net X) (c : Cost X) (u v : X) :
    N.dist c N.root v ≤ N.dist c N.root u + N.dist c u v := by
  by_cases hu : Reach N.root N.arcs u
  · by_cases hv : Reach u N.arcs v
    · obtain ⟨ha,hr,_⟩ := N.route_spec c _ _ hu
      obtain ⟨hb,hs,_⟩ := N.route_spec c _ _ hv
      apply le_trans _ (c.union (N.route c N.root u) (N.route c u v))
      exact N.distance_bound c _ _ (union_subset ha hb)
        (concatenate hr hs subset_union_left subset_union_right)
    · have he : N.dist c u v = c.bill N.arcs := by rw [Net.dist,Net.route,dite_eq_right hv]
      rw [he]
      exact (c.mono (N.valid_route c N.root v)).trans
        (le_add_of_nonneg_left (N.distance_pos ..))
  · have he : N.dist c N.root u = c.bill N.arcs := by rw [Net.dist,Net.route,dite_eq_right hu]
    rw [he]
    exact (c.mono (N.valid_route c N.root v)).trans
      (le_add_of_nonneg_right (N.distance_pos ..))

private theorem price_one {N : Net X} {a : Allocation X} {j : ℕ} (c : Cost X) :
    a.phi N c j 1 = ∑ i ∈ range j, a.layer N c i := by
  simp [Allocation.phi,Allocation.price]

private theorem layer_positive {N : Net X} {a : Allocation X} {j i : ℕ}
    (ha : a.Rules N j) (hi : i < j) (c : Cost X) : 0 ≤ a.layer N c i := by
  refine sum_nonneg fun w hw => mul_nonneg (ha.bounds w ?_).1 (N.distance_pos ..)
  exact (in_words.mp hw).trans_le hi

private theorem distance_layer {N : Net X} {a : Allocation X} {j : ℕ}
    (ha : a.Rules N j) (c : Cost X) (t : X) (ht : t ∈ N.terminals) :
    N.dist c N.root t ≤ a.phi N c j 1 := by
  let d (x : X) := N.dist c N.root x
  let due (p : List X) := a.mass p t * (d t - d (atEnd N.root p))
  have step (i : ℕ) (hi : i < j) :
      ∑ p ∈ words X i, due p ≤ a.layer N c i + ∑ p ∈ words X (i+1), due p := by
    rw [Allocation.layer,← sum_add_distrib,sum_layer]
    apply sum_le_sum
    intro p hp
    have he := in_words.mp hp
    calc
      due p = ∑ v : X, a.mass (v::p) t * (d t - d (atEnd N.root p)) := by
        unfold due
        rw [ha.add p (he.trans_lt hi),Finset.sum_apply,sum_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro v _
        have hlen : (v::p).length ≤ j := by simp [he,hi]
        have hm := (ha.bounds (v::p) hlen).2 t
        have hcost : d v - d (atEnd N.root p) ≤ N.dist c (atEnd N.root p) v := by
          rw [sub_le_iff_le_add']
          exact distance_triangle N c _ _
        have hle := (mul_le_mul_of_nonneg_left hcost hm.1).trans
          (mul_le_mul_of_nonneg_right hm.2 (N.distance_pos ..))
        change _ ≤ a.cap (v::p) * N.dist c (atEnd N.root p) v + a.mass (v::p) t * (d t - d v)
        linarith only [hle]
  have telescoping (i : ℕ) (hi : i ≤ j) :
      d t ≤ (∑ k ∈ range i, a.layer N c k) + ∑ p ∈ words X i, due p := by
    induction i with
    | zero => simp [words,due,ha.unit t ht,atEnd,d]
    | succ i ih =>
      rw [sum_range_succ,add_assoc]
      exact (ih (by omega)).trans (add_le_add le_rfl (step i hi))
  have hz : ∑ p ∈ words X j, due p = 0 := by
    apply sum_eq_zero
    intro p hp
    unfold due
    rw [ha.leaf p (in_words.mp hp)]
    split
    · rename_i he
      rw [he,sub_self,mul_zero]
    · rw [zero_mul]
  rw [price_one]
  simpa only [hz,add_zero] using telescoping j le_rfl

private theorem repeated_cost {N : Net X} {a : Allocation X} {j : ℕ}
    (ha : a.Rules N j) (hh : 0 < j) (c : Cost X) (m : ℕ) :
    total N.terminals (fun _ => a.experiment N c j) m ≤ (m:ℝ)*a.phi N c j 1 := by
  calc
    _ ≤ ∑ _i ∈ range m, a.phi N c j 1 := by
      apply sum_le_sum
      intro i _
      rw [ha.cost hh,price_one]
      apply sum_le_sum
      intro k hk
      have hp : Allocation.price j (discount i) k ≤ 1 := by
        unfold Allocation.price
        split
        · exact discount_le i
        · exact le_rfl
      exact mul_le_of_le_one_left (layer_positive ha (mem_range.mp hk) c) hp
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem path_round (hh : 0 < G.height) (hs : G.Spans G.arcs)
    {a : Allocation X} (ha : a.Rules (net G) G.height) (hw : supported G a) (c : Cost X) :
    G.Valid (recover G a c) ∧ G.Spans (recover G a c) ∧
    c.bill (recover G a c) ≤ layerRatio G * a.phi (net G) c G.height 1 := by
  let N := net G
  let m := Nat.clog 2 (Fintype.card T)+1
  let f := fun _ : ℕ => a.experiment N c G.height
  have hl : a.Live N G.height := by
    intro i hi w hword hpos
    have he : (fromEnd G.root w,atEnd G.root w) ∈ G.arcs := by
      by_contra hn
      exact hpos.ne' (hw i hi w hword hn)
    exact .step .root he
  have hr : ∀ i < m, Regular N c ((G.height+1:ℕ):ℝ) (f i) :=
    fun _ _ => ha.regular hl c
  have hfeas : N.Feasible N.arcs := by
    refine ⟨Subset.refl _,?_⟩
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact hs t
  have hm : N.terminals.card ≤ 2^m := by
    apply le_trans (show N.terminals.card ≤ Fintype.card T from card_image_le.trans_eq card_univ)
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  have hp : 0 ≤ a.phi N c G.height 1 := by
    rw [price_one]
    exact sum_nonneg fun i hi => layer_positive ha (mem_range.mp hi) c
  obtain ⟨ht,hcost⟩ := rounding (Nat.succ_pos G.height) hr hfeas hm hp (distance_layer ha c)
  refine ⟨G.valid_iff.mpr ht.1.1,fun t => ht.1.2 _ (mem_image.mpr ⟨t,mem_univ _,rfl⟩),?_⟩
  apply hcost.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (repeated_cost ha hh c m) (by positivity))
    le_rfl).trans_eq
  unfold m layerRatio N
  push_cast
  ring

end DirectedSteiner.Lower.Flow
