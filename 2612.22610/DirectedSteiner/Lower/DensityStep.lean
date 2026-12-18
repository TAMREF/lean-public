import DirectedSteiner.Lower.ScaleMass
import DirectedSteiner.Lower.PartialGKR
import DirectedSteiner.Lower.WeightedFix

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def density (k j : ℕ) (W q : ℝ) := 8 * ((j:ℝ)+1) * j * inner k j 0 * W / q

def plan (G : Net V) (c : Cost V) (p : V → ℝ) (k j : ℕ) (W q : ℝ) (a : Allocation V) :=
  PartialRules a G j ∧ a.Live G j ∧ normalized a G p ∧
  a.phi G c j 1 ≤ 4 * (j:ℝ) * inner k j 0 * W / q

def attempt (G : Net V) (c : Cost V) (p : V → ℝ) (k j : ℕ) (W q : ℝ) : Arcs V :=
  if h : ∃ a, plan G c p k j W q a then
    let g := h.choose.experiment G c j
    (choose ((j:ℝ)+1) G.terminals (fun t => density k j W q * p t) g).take G.terminals
  else ∅

theorem attempt_bound {p : V → ℝ} {k : ℕ} {W q : ℝ}
    (hj : 0 < j) (hk : G.terminals.card ≤ k) (hp : ∀ t ∈ G.terminals, 0 ≤ p t)
    (hw : 0 < W) (hq : 0 < q)
    {A : Arcs V} (ha : A ⊆ G.arcs) (hc : c.bill A ≤ W)
    (hval : 1 ≤ value G p A) (hv : q ≤ 2 * value G p A) :
    let B := attempt G c p k j W q
    B ⊆ G.arcs ∧ 0 < value G p B ∧ c.bill B < density k j W q * value G p B := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hi : (0:ℝ) < inner k j 0 := by exact_mod_cast inner_pos k j 0
  have ex : ∃ a, plan G c p k j W q a := by
    obtain ⟨a,hr,hl,hn,hphi⟩ := comparison_plan hj hk ha hval c
    refine ⟨a,hr,hl,hn,hphi.trans ?_⟩
    have hpos : 0 < value G p A := by linarith
    rw [div_le_div_iff₀ hpos hq]
    calc
      _ ≤ 2 * (j:ℝ) * inner k j 0 * W * (2 * value G p A) := by
        have := c.nonneg A
        gcongr
      _ = _ := by ring
  obtain ⟨hr,hl,hn,hcost⟩ := ex.choose_spec
  obtain ⟨hs,_,hg,he⟩ := partial_gkr hr hl hj c
  have hd : 0 < density k j W q := by unfold density; positivity
  have hc' : ((j:ℝ)+1) * expected G.terminals 1 (ex.choose.experiment G c j) <
      density k j W q := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left hcost (by positivity : (0:ℝ) ≤ j+1)).trans_lt ?_
    calc
      _ = density k j W q / 2 := by unfold density; ring
      _ < _ := by linarith
  rw [attempt,dite_eq_left ex]
  exact weighted_fix (by positivity) hd hp hn hs hg hc'

end DirectedSteiner.Rounding.Prize
