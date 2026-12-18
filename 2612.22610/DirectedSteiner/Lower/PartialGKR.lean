import DirectedSteiner.Lower.WeightedRules

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize
open Allocation Gamble
variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem PartialRules.valid {a : Allocation V} (h : PartialRules a G j) (hl : a.Live G j) (c : Cost V)
    {d : ℕ} {w : List V} (he : w.length + d = j) :
    Valid (a.draw G c d w) G c a w d := by
  induction d generalizing w with
  | zero =>
    rw [Nat.add_zero] at he
    rw [draw]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.cast_zero,zero_add]
      apply leaf_score
      · intro t; rw [h.leaf w he t]; simp [Packet.final,mul_ite]
      · intro t
        refine ⟨((h.bounds w he.le).2 t).1,?_⟩
        simp only [Packet.final]; split <;> norm_num
    · intro i
      simp only [mean,Packet.stats,Packet.final]
      split
      · exact G.distance_pos ..
      · exact le_rfl
    · intro hp z hz
      cases hz
      exact Packet.final_good (hl.step he.le hp) _
  | succ d ih =>
    have hw : w.length < j := by omega
    have hp := (h.bounds w hw.le).1
    have hm := (h.bounds w hw.le).2
    have hc (v : V) := (h.bounds (v::w) (by simp; omega)).1
    have hi (v : V) := ih (w:=v::w) (by simp; omega)
    rw [draw]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.cast_succ]
      apply Score.enter
      apply Variance.result _ hp hm
      rw [h.add w hw]
      exact bundle_variance hp (fun v _ => (hi v).score.gate (hc v) (h.child w hw v))
    · apply Nonneg.enter
      exact bundle_pos (fun v _ => (hi v).pos.select nonneg_skip _ _)
    · intro hw'
      apply Links.enter _ (hl.step hw.le hw')
      apply bundle_links
      intro v _
      exact Links.select (hc v) (h.child w hw v) hw' (hi v).links (fun _ => links_skip)

private theorem PartialRules.step_cost {a : Allocation V} (h : PartialRules a G j) (c : Cost V) (q : ℝ) {i : ℕ} (hi : i < j) :
    a.due G c j q i =
    (∑ w ∈ words V i, a.cap w * delta G c w) + a.due G c j q (i+1) := by
  rw [due,due,sum_layer,← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  have he := in_words.mp hw
  rw [show j-i = j-(i+1)+1 by omega,draw,enter_cost,bundle_cost,mul_add,mul_sum]
  refine congrArg (fun x => a.cap w * delta G c w + x) ?_
  apply sum_congr rfl
  intro v _
  exact gate_cost (h.bounds (v::w) (by simp [he]; omega)).1
    (h.child w (he.trans_lt hi) v) _ _ _

private theorem PartialRules.tail_cost {a : Allocation V} (h : PartialRules a G j) (c : Cost V) (q : ℝ) {i : ℕ} (hi : i+1 = j) :
    a.due G c j q j = q * a.layer G c i := by
  rw [due,layer,mul_sum,Nat.sub_self,← hi]
  apply sum_congr rfl
  intro w hw
  have he := (in_words.mp hw).trans hi
  rw [draw]
  by_cases ht : atEnd G.root w ∈ G.terminals
  · simp [expected,mean,Packet.stats,Packet.final,ht,delta]
    ring
  · have hz := h.labels w he.le _ ht
    rw [h.leaf w he,ite_eq_left rfl] at hz
    rw [hz,zero_mul,zero_mul,mul_zero]

private theorem PartialRules.account {a : Allocation V} (h : PartialRules a G j) (c : Cost V) (q : ℝ) {i : ℕ} (hi : i < j) :
    expected G.terminals q (a.experiment G c j) =
    (∑ l ∈ range i, price j q l * a.layer G c l) + a.due G c j q (i+1) := by
  induction i with
  | zero =>
    have he := h.step_cost c q hi
    rw [sum_range_zero,zero_add]
    simpa [due,words,experiment,h.top,delta,fromEnd,atEnd] using he
  | succ i ih =>
    rw [ih (by omega),h.step_cost c q hi,sum_range_succ,price,ite_eq_right hi.ne,one_mul,add_assoc (G:=ℝ)]
    rfl

private theorem PartialRules.cost {a : Allocation V} (h : PartialRules a G j) (hj : 0 < j) (c : Cost V) (q : ℝ) :
    expected G.terminals q (a.experiment G c j) = a.phi G c j q := by
  cases j with
  | zero => omega
  | succ i =>
    rw [h.account c q (Nat.lt_succ_self i),h.tail_cost c q rfl,phi,sum_range_succ,
      price,ite_eq_left rfl]

theorem partial_gkr {a : Allocation V} (h : PartialRules a G j) (hl : a.Live G j)
    (hj : 0 < j) (c : Cost V) :
    let g := a.experiment G c j
    g.Score ((j:ℝ)+1) 1 (a.mass []) ∧ g.Nonneg ∧ g.Links G c G.root ∅ ∧
    expected G.terminals 1 g = a.phi G c j 1 := by
  obtain ⟨hs,hp,he⟩ := h.valid hl c (w:=[]) (d:=j) (by simp)
  rw [h.top] at hs he
  exact ⟨hs,hp,he one_pos,h.cost hj c 1⟩

end DirectedSteiner.Rounding.Prize
