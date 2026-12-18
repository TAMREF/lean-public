import DirectedSteiner.Lower.EarlyLayers

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem padded_phi {S : Shape} {r : V → ℕ} {x : Vector V} {C : Copy V}
    (hp : LayerPlan G r S x C) (c : Cost V) (l : ℕ) :
    C.toAllocation.phi G c S.levels (discount l) ≤ c.value x G.arcs := by
  let z (i : ℕ) : Vector V := fun e => if r e.1 = i then x e else 0
  have hz (i : ℕ) (hi : i < S.levels) :
      C.toAllocation.layer G c i ≤ c.value (z i) G.arcs := by
    have ha := G.charge (x:=z i) c (fromEnd G.root) (atEnd G.root) C.cap C.flow 1
      (hp.2.1.routes i hi) (fun e he => by rw [one_mul]; exact hp.2.2 i hi e he)
    rw [one_mul] at ha
    exact ha
  calc
    _ ≤ ∑ i ∈ range S.levels, c.value (z i) G.arcs := by
      apply sum_le_sum
      intro i hi
      have hq : 0 ≤ Allocation.price S.levels (discount l) i ∧
          Allocation.price S.levels (discount l) i ≤ 1 := by
        unfold Allocation.price
        split
        · exact ⟨(discount_pos _).le,discount_le _⟩
        · exact ⟨zero_le_one,le_rfl⟩
      have hc : 0 ≤ c.value (z i) G.arcs := by
        apply sum_nonneg
        intro e he
        apply mul_nonneg (c.pos _)
        unfold z
        split
        · exact (hp.1.bounds e he).1
        · exact le_rfl
      exact (mul_le_mul_of_nonneg_left (hz i (mem_range.mp hi)) hq.1).trans
        (mul_le_of_le_one_left hc hq.2)
    _ ≤ _ := by
      unfold Cost.value
      rw [sum_comm]
      apply sum_le_sum
      intro e he
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (c.pos _)
      simp only [z,sum_ite_eq,mem_range]
      split
      · exact le_rfl
      · exact (hp.1.bounds e he).1

theorem padded_exact {A : Arcs V} {S : Shape} {r : V → ℕ}
    (ha : G.Feasible A) (ht : G.terminals.Nonempty)
    {P : Paths G A S} (hp : UniqueSteps P r) :
    ∃ C, LayerPlan G r S (incidence A) C := by
  choose y hy using P.flows ha.1
  have bound (i : ℕ) (hi : i < S.levels) (e : V × V) :
      ∑ w ∈ words V (i+1), y w e ≤
        ∑ w ∈ words V (i+1), (if P.crosses i w e then (1:ℝ) else 0) :=
    sum_le_sum fun w hw => (hy w i hi hw).2 e
  refine ⟨⟨P.assign,y⟩,Net.base_of_tree ha,⟨P.rules ht,fun i hi w hw =>
    (hy w i hi hw).1,fun i hi e _ => (bound i hi e).trans (P.count hi e)⟩,?_⟩
  intro i hi e _
  apply (bound i hi e).trans
  obtain ⟨u,hu⟩ := hp i hi e
  by_cases hc : ∃ w, P.crosses i w e
  · obtain ⟨_,v,hv,_,he⟩ := hc
    have hs : (words V (i+1)).filter (fun w => P.crosses i w e) ⊆ {u} := by
      intro w hw
      obtain ⟨t,ht,rfl,he'⟩ := (mem_filter.mp hw).2
      exact mem_singleton.mpr (hu t ht he').2
    rw [ite_eq_left (hu v hv he).1,incidence,ite_eq_left (P.legal i v he),← sum_filter,sum_const,
      nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card hs).trans_eq (card_singleton u)
  · push Not at hc
    simp only [hc,ite_false,sum_const_zero,incidence]
    split
    · split <;> norm_num
    · exact le_rfl

theorem padded_bound {S : Shape} {r : V → ℕ} {x : Vector V} {C : Copy V}
    (hp : LayerPlan G r S x C) (c : Cost V) :
    G.Tree (extract G c S.levels (fun _ => C)) ∧
    c.bill (extract G c S.levels (fun _ => C)) ≤
      (((S.levels:ℝ)+1)*batches G.terminals.card+1)*c.value x G.arcs := by
  have h := hp.2.1
  have hr : ∀ i < batches G.terminals.card,
      Regular G c (↑(S.levels+1 : ℕ)) (trials G c S.levels (fun _ => C) i) :=
    fun _ _ => h.rules.regular h.live _
  obtain ⟨ht,hb⟩ := rounding (Nat.succ_pos S.levels) hr hp.1.feasible (batches_cover _)
    (hp.1.objective c) (fun _ ht => hp.1.shortcut c ht)
  refine ⟨ht,hb.trans ?_⟩
  rw [add_mul _ 1 (c.value x G.arcs),one_mul,mul_assoc,Nat.cast_succ]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := sum_le_sum (s:=range (batches G.terminals.card)) (fun i _ => padded_phi hp c i)
  rw [sum_const,card_range,nsmul_eq_mul] at he
  simpa only [total,trials,h.rules.cost S.pos] using he

end DirectedSteiner.Rounding.FiniteLP
