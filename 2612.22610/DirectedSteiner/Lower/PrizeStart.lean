import DirectedSteiner.Lower.BallAccess
import DirectedSteiner.Lower.PrizeScaling

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def eligible (G : Net V) (c : Cost V) (B : ℝ) :=
  G.terminals.filter (inside G c B)

def free (G : Net V) (c : Cost V) := G.arcs.filter fun e => c.val e = 0

def restricted (G : Net V) (c : Cost V) (B : ℝ) (p : V → ℝ) (x : V) :=
  if x ∈ eligible G c B then p x else 0


set_option linter.unusedSectionVars false in
theorem free_optimal (G : Net V) (c : Cost V) {p : V → ℝ}
    (hp : ∀ t ∈ G.terminals, 0 ≤ p t) :
    free G c ⊆ G.arcs ∧ c.bill (free G c) = 0 ∧
    ∀ A ⊆ G.arcs, c.bill A ≤ 0 → value G p A ≤ value G p (free G c) := by
  refine ⟨filter_subset _ _,sum_eq_zero (fun _ he => (mem_filter.mp he).2),?_⟩
  intro A ha hc
  have sub : A ⊆ free G c := by
    intro e he
    have hb : c.val e ≤ c.bill A := single_le_sum (fun f _ => c.pos f) he
    exact mem_filter.mpr ⟨ha he,le_antisymm (hb.trans hc) (c.pos e)⟩
  have hh : hits G A ⊆ hits G (free G c) := by
    intro t ht
    obtain ⟨h,r⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨h,r.mono sub⟩
  exact sum_le_sum_of_subset_of_nonneg hh (fun t ht _ => hp t (mem_filter.mp ht).1)

theorem eligible_hits {B : ℝ} {p : V → ℝ} (hp : ∀ t ∈ G.terminals, 0 ≤ p t) :
    let f := restricted G c B p
    (∀ A, value G f A ≤ value G p A) ∧
    ∀ A ⊆ G.arcs, c.bill A ≤ B → hits G A ⊆ eligible G c B ∧ value G f A = value G p A := by
  constructor
  · intro A
    refine sum_le_sum fun t ht => ?_
    unfold restricted
    split
    · exact le_rfl
    · exact hp t (mem_filter.mp ht).1
  intro A ha hc
  have sub : hits G A ⊆ eligible G c B := by
    intro t ht
    obtain ⟨h,r⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨h,inside_mono ha r hc⟩
  exact ⟨sub,sum_congr rfl (fun t ht => ite_eq_left (sub ht))⟩

theorem prize_start {B : ℝ} {p : V → ℝ} (hp : ∀ t ∈ G.terminals, 0 ≤ p t) :
    (∀ A ⊆ G.arcs, c.bill A ≤ B → value G p A = 0) ∨
    ∃ t ∈ eligible G c B, 0 < p t ∧
      (∀ x ∈ G.terminals, 0 ≤ restricted G c B p x ∧ restricted G c B p x ≤ p t) ∧
      G.route c G.root t ⊆ G.arcs ∧ c.bill (G.route c G.root t) ≤ B ∧
      p t ≤ value G p (G.route c G.root t) := by
  by_cases h : ∃ x ∈ eligible G c B, 0 < p x
  · right
    obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨t,ht,hm⟩ := exists_max_image (eligible G c B) p ⟨x,hx⟩
    have hpos := hx'.trans_le (hm x hx)
    obtain ⟨ht',hr,hc⟩ := mem_filter.mp ht
    obtain ⟨ha,hreach,_⟩ := G.route_spec c G.root t hr
    refine ⟨t,ht,hpos,?_,ha,hc,?_⟩
    · intro y hy
      unfold restricted
      split
      · rename_i h'
        exact ⟨hp y hy,hm y h'⟩
      · exact ⟨le_rfl,hpos.le⟩
    · have ht'' : t ∈ hits G (G.route c G.root t) := mem_filter.mpr ⟨ht',hreach⟩
      exact single_le_sum (fun y hy => hp y (mem_filter.mp hy).1) ht''
  left
  intro A ha hc
  have sub := ((eligible_hits hp).2 A ha hc).1
  refine sum_eq_zero fun t ht => le_antisymm ?_ (hp t (mem_filter.mp ht).1)
  exact le_of_not_gt fun hpos => h ⟨t,sub ht,hpos⟩

end DirectedSteiner.Rounding.Prize
