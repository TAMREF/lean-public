import DirectedSteiner.Lower.WeightedRules

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize
open Gamble
variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

omit [Fintype V] in
private theorem weighted_miss {r : ℝ} {M : V → ℝ} {g : Gamble V}
    (hr : 0 < r) (hs : g.Score r 1 M) (t : V) :
    Moment.miss r g.mean t ≤ 1 - M t / r := by
  have hf : g.mean.first t = M t := by simpa only [one_mul] using hs.first t
  have hq : g.mean.second t ≤ r * M t := by simpa only [one_mul] using hs.second t
  have hd := div_le_div_of_nonneg_right hq (sq_nonneg r)
  rw [show r * M t / r^2 = M t / r by field_simp] at hd
  rw [Moment.miss,hf,mul_div_assoc]
  linarith only [hd]

set_option linter.unusedSectionVars false in
theorem weighted_fix {p M : V → ℝ} {r D : ℝ} {g : Gamble V}
    (hr : 0 < r) (hd : 0 < D) (hp : ∀ t ∈ G.terminals, 0 ≤ p t)
    (hm : ∑ t ∈ G.terminals, p t * M t = 1) (hs : g.Score r 1 M)
    (hl : g.Links G c G.root ∅) (hc : r * expected G.terminals 1 g < D) :
    let A := (choose r G.terminals (fun t => D * p t) g).take G.terminals
    A ⊆ G.arcs ∧ 0 < value G p A ∧ c.bill A < D * value G p A := by
  let d := fun t => D * p t
  let a := choose r G.terminals d g
  have hd' : ∀ t ∈ G.terminals, 0 ≤ d t :=
    fun t ht => mul_nonneg hd.le (hp t ht)
  have ha : a.Good G c G.root ∅ :=
    hl a (g.fixed _ (Moment.charge_affine r G.terminals d)).1
  have hmiss : (∑ t ∈ G.terminals, d t * Moment.miss r g.mean t) ≤
      (∑ t ∈ G.terminals, d t) - D / r * (∑ t ∈ G.terminals, p t * M t) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun t ht => ?_
    apply (mul_le_mul_of_nonneg_left (weighted_miss hr hs t) (hd' t ht)).trans_eq
    dsimp only [d]
    ring
  rw [hm,mul_one] at hmiss
  have hb : c.bill (a.take G.terminals) + (∑ t ∈ remain a G.terminals, d t) <
      ∑ t ∈ G.terminals, d t := by
    calc
      _ ≤ a.amount G.terminals + ∑ t ∈ remain a G.terminals, d t :=
        add_le_add (ha.cost _) le_rfl
      _ ≤ _ := actual a r G.terminals d hd'
      _ ≤ _ := (g.fixed _ (Moment.charge_affine r G.terminals d)).2
      _ < _ := by
        have hcost := (lt_div_iff₀' hr).mpr hc
        rw [Moment.charge,sum_add_distrib]
        rw [expected,one_mul] at hcost
        linarith only [hcost,hmiss]
  have hcover : (∑ t ∈ G.terminals, d t) ≤
      D * value G p (a.take G.terminals) + ∑ t ∈ remain a G.terminals, d t := by
    rw [value,gain,hits,remain,sum_filter,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    by_cases h : Reach G.root (a.take G.terminals) t
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (by split <;> simp [hd' t ht])
    · have hz : a.score t = 0 := by_contra fun hn => h (ha.hits _ t ht hn)
      rw [ite_eq_right h,mul_zero,zero_add,ite_eq_left hz]
  have hcost : c.bill (a.take G.terminals) < D * value G p (a.take G.terminals) :=
    lt_of_add_lt_add_right (hb.trans_le hcover)
  refine ⟨ha.legal _,?_,hcost⟩
  exact pos_of_mul_pos_right ((c.nonneg _).trans_lt hcost) hd.le

end DirectedSteiner.Rounding.Prize
