import DirectedSteiner.Lower.DensityStep

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def residual (G : Net V) (A : Arcs V) := retarget G (G.terminals \ hits G A)

def collect (G : Net V) (c : Cost V) (p : V → ℝ) (k j : ℕ) (W q : ℝ) :
    ℕ → Arcs V → Arcs V
  | 0, A => A
  | i+1, A =>
    if q ≤ 2 * value G p A then A
    else collect G c p k j W q i (A ∪ attempt (residual G A) c p k j W q)

def dense (G : Net V) (c : Cost V) (p : V → ℝ) (k j : ℕ) (W q : ℝ) :=
  collect G c p k j W q k ∅

omit [Fintype V] in
private theorem merge_gain {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (G : Net V) (B A : Arcs V) :
    value G f A ≤ value G f B + value (residual G B) f A ∧
    value G f B + value (residual G B) f A ≤ value G f (B ∪ A) := by
  have hd : Disjoint (hits G B) (hits (residual G B) A) := by
    apply disjoint_left.mpr
    intro t ht ha
    exact (mem_sdiff.mp (mem_filter.mp ha).1).2 ht
  unfold value gain
  rw [← sum_union hd]
  constructor
  · apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => hf t)
    intro t ht
    obtain ⟨hmem,hr⟩ := mem_filter.mp ht
    by_cases hb : t ∈ hits G B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hmem,hb⟩,hr⟩)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => hf t)
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨hmem,hr⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hmem,hr.mono subset_union_left⟩
    · obtain ⟨hmem,hr⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_sdiff.mp hmem).1,hr.mono subset_union_right⟩

omit [Fintype V] in
private theorem residual_shrinks {f : V → ℝ} {B C : Arcs V}
    (h : 0 < value (residual G B) f C) :
    (residual G (B ∪ C)).terminals.card < (residual G B).terminals.card := by
  have hs : (residual G (B ∪ C)).terminals ⊆ (residual G B).terminals := by
    intro t ht
    obtain ⟨hmem,hmiss⟩ := mem_sdiff.mp ht
    refine mem_sdiff.mpr ⟨hmem,fun hb => hmiss ?_⟩
    exact mem_filter.mpr ⟨hmem,(mem_filter.mp hb).2.mono subset_union_left⟩
  have hn : (hits (residual G B) C).Nonempty := by
    by_contra he
    simp [value,gain,not_nonempty_iff_eq_empty.mp he] at h
  obtain ⟨t,ht⟩ := hn
  obtain ⟨hmem,hr⟩ := mem_filter.mp ht
  apply card_lt_card
  refine (ssubset_iff_of_subset hs).mpr ⟨t,hmem,fun ht' => ?_⟩
  exact (mem_sdiff.mp ht').2 (mem_filter.mpr ⟨(mem_sdiff.mp hmem).1,hr.mono subset_union_right⟩)

omit [Fintype V] in
private theorem integral_gain {p : V → ℕ} {A : Arcs V}
    (h : 0 < value G (fun v => p v) A) : 1 ≤ value G (fun v => p v) A := by
  unfold value gain at *
  rw [← Nat.cast_sum] at h ⊢
  have hp : 0 < ∑ t ∈ hits G A, p t := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ ∑ t ∈ hits G A, p t from hp)

theorem density_bound {p : V → ℕ} {k : ℕ} {W q : ℝ}
    (hj : 0 < j) (hk : G.terminals.card ≤ k) (hw : 0 < W) (hq : 0 < q)
    {A : Arcs V} (ha : A ⊆ G.arcs) (hc : c.bill A ≤ W)
    (hv : q ≤ value G (fun v => p v) A) :
    let f := fun v => (p v : ℝ)
    let B := dense G c f k j W q
    B ⊆ G.arcs ∧ q ≤ 2 * value G f B ∧ c.bill B ≤ density k j W q * value G f B := by
  let f := fun v => (p v : ℝ)
  have hf (v : V) : 0 ≤ f v := Nat.cast_nonneg _
  have hd : 0 ≤ density k j W q := by unfold density; positivity
  have comparison (B : Arcs V) : q ≤ value G f B + value (residual G B) f A :=
    hv.trans (merge_gain hf G B A).1
  have loop (i : ℕ) (B : Arcs V) (hb : B ⊆ G.arcs)
      (hcost : c.bill B ≤ density k j W q * value G f B)
      (hi : (residual G B).terminals.card ≤ i) :
      let R := collect G c f k j W q i B
      R ⊆ G.arcs ∧ q ≤ 2 * value G f R ∧ c.bill R ≤ density k j W q * value G f R := by
    induction i generalizing B with
    | zero =>
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
      have hz : value (residual G B) f A = 0 := by simp [value,gain,hits,he]
      rw [collect]
      exact ⟨hb,by linarith [comparison B],hcost⟩
    | succ i ih =>
      rw [collect]
      split
      · rename_i he
        exact ⟨hb,he,hcost⟩
      · rename_i he
        have hr : q ≤ 2 * value (residual G B) f A := by linarith [comparison B]
        have hp : 0 < value (residual G B) f A := by linarith
        have hk' : (residual G B).terminals.card ≤ k :=
          (card_le_card (show (residual G B).terminals ⊆ G.terminals from sdiff_subset)).trans hk
        obtain ⟨hleg,hgain,hbill⟩ :=
          attempt_bound (G:=residual G B) (p:=f) hj hk' (fun v _ => hf v) hw hq ha hc
            (integral_gain hp) hr
        let C := attempt (residual G B) c f k j W q
        apply ih (B ∪ C) (union_subset hb hleg)
        · refine (c.union B C).trans ((add_le_add hcost hbill.le).trans ?_)
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (merge_gain hf G B C).2 hd
        · exact Nat.lt_succ_iff.mp ((residual_shrinks hgain).trans_le hi)
  apply loop k ∅ (empty_subset _)
  · have hv' : 0 ≤ value G f ∅ := sum_nonneg (fun v _ => hf v)
    simpa [Cost.bill] using mul_nonneg hd hv'
  · exact (card_le_card (show (residual G ∅).terminals ⊆ G.terminals from sdiff_subset)).trans hk

end DirectedSteiner.Rounding.Prize
