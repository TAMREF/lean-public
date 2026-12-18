import DirectedSteiner.Lower.PrizeOptimize
import DirectedSteiner.Lower.PrizeWitness

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {V : Type} [Fintype V] (M : Market V) (p : V → ℝ)

def optimizedAttempt (k J : ℕ) (q : ℝ) :=
  let g := (optimized M p J).experiment M.G M.c M.j
  (choose ((M.j:ℝ)+1) M.G.terminals
    (fun t => density k M.j M.P q * p t) g).take M.G.terminals

theorem optimized_density (hm : M.Limits) (h1 : M.q = 1)
    (hp : ∀ t ∈ M.G.terminals, p t = 0 ∨ 1 ≤ p t) {k J : ℕ}
    (hk : M.G.terminals.card ≤ k) {q : ℝ} (hq : 0 < q) (hJ : q ≤ J)
    {A : Arcs V} (ha : A ⊆ M.G.arcs) (hc : M.c.bill A ≤ M.P)
    (hv : q ≤ 2 * value M.G p A) :
    let B := optimizedAttempt M p k J q
    B ⊆ M.G.arcs ∧ 0 < value M.G p B ∧
      M.c.bill B < density k M.j M.P q * value M.G p B := by
  have hJ' : 0 < J := Nat.cast_pos.mp (hq.trans_le hJ)
  have hw := hm.positive
  have hj := hm.depth
  have hj' : (1:ℝ) ≤ M.j := by exact_mod_cast hj
  have hi : (1:ℝ) ≤ inner k M.j 0 := by exact_mod_cast inner_pos k M.j 0
  have hi' := one_le_mul_of_one_le_of_one_le hj' hi
  have hpos : 0 < value M.G p A := by linarith
  obtain ⟨z,hz,hcost⟩ := weighted_comparator M p hm h1 hp hk ha hc hpos
  obtain ⟨hr,hl,hn,hphi⟩ := optimize M p hm h1 hJ' hz
  obtain ⟨hs,_,hg,he⟩ := partial_gkr hr hl hj M.c
  have hd : 0 < density k M.j M.P q := by unfold density; positivity
  have ht : 0 < (M.j:ℝ)*inner k M.j 0*M.P/q := by positivity
  have ha' : objective M p z ≤ 4 * M.j * (inner k M.j 0 : ℝ) * M.P / q := by
    refine hcost.trans ?_
    rw [div_le_div_iff₀ hpos hq]
    calc
      _ ≤ 2 * (M.j:ℝ) * inner k M.j 0 * M.P * (2 * value M.G p A) := by
        have := M.c.nonneg A
        gcongr
      _ = _ := by ring
  have hb : M.P/J ≤ (M.j:ℝ)*inner k M.j 0*M.P/q :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hw.le hi') (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hq hJ)
  have hx : ((M.j:ℝ)+1) * expected M.G.terminals 1 ((optimized M p J).experiment M.G M.c M.j) <
      density k M.j M.P q := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hphi.trans (add_le_add ha' hb))
      (by positivity : (0:ℝ) ≤ M.j+1)).trans_lt ?_
    unfold density
    calc
      _ = 5 * (((M.j:ℝ)+1)*(M.j* (inner k M.j 0:ℝ)*M.P/q)) := by ring
      _ < 8 * (((M.j:ℝ)+1)*(M.j* (inner k M.j 0:ℝ)*M.P/q)) :=
        mul_lt_mul_of_pos_right (by norm_num) (mul_pos (by positivity) ht)
      _ = _ := by ring
  have hp' : ∀ t ∈ M.G.terminals, 0 ≤ p t := by
    intro t ht
    rcases hp t ht with h|h <;> linarith
  exact weighted_fix (by positivity) hd hp' hn hs hg hx

end DirectedSteiner.Rounding.Prize
