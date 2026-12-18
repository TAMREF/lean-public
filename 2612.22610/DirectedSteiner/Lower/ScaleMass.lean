import DirectedSteiner.Lower.WeightedRules
import DirectedSteiner.Rounding.Arity

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def retarget (G : Net V) (S : Finset V) : Net V := ⟨G.root,S,G.arcs⟩

def rescale (a : Allocation V) (Q : ℝ) : Allocation V where
  cap w := if w = [] then 1 else a.cap w / Q
  mass w t := a.mass w t / Q

private theorem rescale_rules {a : Allocation V} {Q : ℝ} {S : Finset V}
    (hj : 0 < j) (h : a.Rules (retarget G S) j) (hs : S ⊆ G.terminals) (hQ : 1 ≤ Q) :
    PartialRules (rescale a Q) G j := by
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have bound (w : List V) : a.cap w / Q ≤ (rescale a Q).cap w := by
    by_cases hw : w = []
    · subst w
      simpa [rescale,h.top] using (div_le_one hq).mpr hQ
    · simp [rescale,hw]
  constructor
  · simp [rescale]
  · intro w hw
    obtain ⟨hc,hm⟩ := h.bounds w hw
    refine ⟨(div_nonneg hc hq.le).trans (bound w),fun t => ?_⟩
    exact ⟨div_nonneg (hm t).1 hq.le,(div_le_div_of_nonneg_right (hm t).2 hq.le).trans (bound w)⟩
  · intro w hw v
    refine le_trans ?_ (bound w)
    simpa [rescale] using div_le_div_of_nonneg_right (h.child w hw v) hq.le
  · intro w hw
    funext t
    simp only [rescale,h.add w hw]
    rw [Finset.sum_apply,Finset.sum_apply,sum_div]
  · intro w hw t
    have hn : w ≠ [] := by rintro rfl; simp at hw; omega
    by_cases ht : t = atEnd G.root w <;> simp [rescale,h.leaf w hw,hn,retarget,ht]
  · intro w hw t ht
    have he := h.labels w hw t (fun ht' => ht (hs ht'))
    simp [rescale,he]

private theorem cap_word (a : Allocation V) (Q : ℝ) {i : ℕ} {w : List V}
    (hw : w ∈ words V (i+1)) : (rescale a Q).cap w = a.cap w / Q := by
  have hn : w ≠ [] := by
    have he := in_words.mp hw
    rintro rfl
    simp at he
  exact ite_eq_right hn

omit [Fintype V] in
private theorem dist_retarget (S : Finset V) (c : Cost V) (u v : V) :
    (retarget G S).dist c u v = G.dist c u v := by
  by_cases hr : Reach u G.arcs v
  · obtain ⟨hs,hp,_⟩ := G.route_spec c u v hr
    obtain ⟨hs',hp',_⟩ := (retarget G S).route_spec c u v hr
    exact le_antisymm ((retarget G S).distance_bound c u v hs hp)
      (G.distance_bound c u v hs' hp')
  · have hr' : ¬ Reach u (retarget G S).arcs v := hr
    rw [Net.dist,Net.dist,Net.route,Net.route,dite_eq_right hr',dite_eq_right hr]
    rfl

private theorem rescale_phi (a : Allocation V) (S : Finset V) (Q : ℝ) (c : Cost V) :
    (rescale a Q).phi G c j 1 = a.phi (retarget G S) c j 1 / Q := by
  rw [Allocation.phi,Allocation.phi,sum_div]
  apply sum_congr rfl
  intro i _
  rw [mul_div_assoc]
  apply congrArg (fun x => Allocation.price j 1 i * x)
  rw [Allocation.layer,Allocation.layer,sum_div]
  apply sum_congr rfl
  intro w hw
  rw [cap_word a Q hw,div_mul_eq_mul_div,Allocation.delta,Allocation.delta,dist_retarget]
  rfl

private theorem rescale_normalized {a : Allocation V} {p : V → ℝ} {A : Arcs V}
    (h : a.Rules (retarget G (hits G A)) j) (hq : 0 < value G p A) :
    normalized (rescale a (value G p A)) G p := by
  have hs : hits G A ⊆ G.terminals := filter_subset _ _
  unfold normalized
  rw [← sum_subset hs]
  · conv_rhs => rw [← div_self hq.ne']
    change _ = (∑ t ∈ hits G A, p t) / value G p A
    rw [sum_div]
    apply sum_congr rfl
    intro t ht
    simp only [rescale,h.unit t ht,← mul_div_assoc,mul_one]
  · intro t _ ht
    simp [rescale,h.labels [] (Nat.zero_le j) t ht]

theorem comparison_plan {p : V → ℝ} {A : Arcs V} {k : ℕ}
    (hj : 0 < j) (hk : G.terminals.card ≤ k) (ha : A ⊆ G.arcs)
    (hq : 1 ≤ value G p A) (c : Cost V) :
    ∃ a : Allocation V, PartialRules a G j ∧ a.Live G j ∧ normalized a G p ∧
      a.phi G c j 1 ≤ 2 * j * (inner k j 0 : ℝ) * c.bill A / value G p A := by
  have hv := zero_lt_one.trans_le hq
  have hs : hits G A ⊆ G.terminals := filter_subset _ _
  have hf : (retarget G (hits G A)).Feasible A :=
    ⟨ha,fun _ ht => (mem_filter.mp ht).2⟩
  have hn : (hits G A).Nonempty := by
    by_contra he
    simp [value,gain,not_nonempty_iff_eq_empty.mp he] at hv
  obtain ⟨C,hc⟩ := represents hf hn (fixed k hj)
    ((card_le_card hs).trans (hk.trans (fixed_wide k hj)))
  refine ⟨rescale C.toAllocation (value G p A),rescale_rules hj hc.rules hs hq,?_,
    rescale_normalized hc.rules hv,?_⟩
  · intro i hi w hw hp
    rw [cap_word _ _ hw] at hp
    exact hc.live i hi w hw ((div_pos_iff_of_pos_right hv).mp hp)
  · rw [rescale_phi _ (hits G A)]
    apply div_le_div_of_nonneg_right _ hv.le
    refine (hc.phi c zero_le_one).trans_eq ?_
    rw [(retarget G (hits G A)).objective c ha,fixed,Shape.budget_eq]
    ring

end DirectedSteiner.Rounding.Prize
