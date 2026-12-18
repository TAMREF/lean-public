import DirectedSteiner.Weights.Single

/-! The learned allocations and quadratic fixing algorithm construct a deterministic tree. The comparison is simultaneous against all feasible solutions, including zero-cost ones. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type} [Fintype V]

def fast (G : Net V) (c : Cost V) (j : ℕ) :=
  if 0 < G.limit c then
    rounded G c (j+1) (fastTrial G c j) (batches G.terminals.card)
  else G.prune (G.backup c)

theorem fast_total {G : Net V} {A : Arcs V} {c : Cost V} {j : ℕ} (h : G.Feasible A)
    (ht : G.terminals.Nonempty) (hp : 0 < G.limit c) (hj : 0 < j) :
    total G.terminals (fastTrial G c j) (batches G.terminals.card) ≤
      26*(j:ℝ)^2*(G.terminals.card:ℝ)^(j:ℝ)⁻¹ * c.bill A := by
  apply (sum_le_sum (s:=range (batches G.terminals.card))
    (fun i _ => (fast_trial h ht hp hj i).2)).trans
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_right _ (c.nonneg _)
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hs := mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ (j:ℝ)*(G.terminals.card:ℝ)^(j:ℝ)⁻¹ by positivity)
  linarith only [hs,count_batches G.terminals.card hj,total_budget G.terminals.card hj]

/-- Theorem 12.3. Strengthened cost bound with one budget. -/
theorem fastup {G : Net V} {A : Arcs V} {j : ℕ} (h : G.Feasible A)
    (hk : 2 ≤ G.terminals.card) (hj : 0 < j) (c : Cost V) :
    G.Tree (fast G c j) ∧
    c.bill (fast G c j) ≤ 53*(j:ℝ)^3*(G.terminals.card:ℝ)^(j:ℝ)⁻¹ * c.bill A := by
  rw [fast]
  have hs := cubic_scale hk hj
  have ht : G.terminals.Nonempty := card_pos.mp (by omega)
  split
  · rename_i hp
    have hr := fun i (_ : i < batches G.terminals.card) => (fast_trial h ht hp hj i).1
    obtain ⟨hv,hb⟩ := rounding (Nat.succ_pos j) hr h.full (batches_cover _) (c.nonneg A)
      (fun _ hx => h.individual c hx)
    refine ⟨hv,hb.trans ?_⟩
    have he := fast_total h ht hp hj
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_succ]
    apply (add_le_add (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ j+1 by positivity))
      le_rfl).trans
    rw [← mul_assoc,← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (c.nonneg A)
    have hm := mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ 2*j by linarith)
      (show 0 ≤ 26*(j:ℝ)^2*(G.terminals.card:ℝ)^(j:ℝ)⁻¹ by positivity)
    linarith only [hm,hs]
  · rename_i hn
    refine ⟨G.pruned _ (G.backup_ok c h.full),?_⟩
    apply ((G.prune_cost _ _).trans (G.backup_bound c)).trans
    exact (le_of_not_gt hn).trans (mul_nonneg (by positivity) (c.nonneg _))

end DirectedSteiner.Rounding
