import DirectedSteiner.Rounding.Arity

/-! Cost-independent projected feasibility. The same algorithm rounds a single copy reused in all batches or a family of copies sharing x. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type} [Fintype V] {G : Net V} {x : Vector V} {j : ℕ}

def Basic (G : Net V) (hj : 0 < j) (x : Vector V) (C : Copy V) :=
  G.Base x ∧ C.Constraints G x (fixed G.terminals.card hj)

def Uniform (G : Net V) (hj : 0 < j) (x : Vector V) (C : ℕ → Copy V) :=
  G.Base x ∧ ∀ i < batches G.terminals.card,
    (C i).Constraints G x (varying G.terminals.card hj i)

theorem basic_exact {A : Arcs V} (ha : G.Feasible A) (ht : G.terminals.Nonempty) (hj : 0 < j) :
    ∃ C, Basic G hj (incidence A) C ∧ ∀ c : Cost V, c.value (incidence A) G.arcs = c.bill A := by
  obtain ⟨C,hc⟩ := represents ha ht _ (fixed_wide G.terminals.card hj)
  exact ⟨C,⟨Net.base_of_tree ha,hc⟩,fun c => G.objective c ha.1⟩

theorem uniform_exact {A : Arcs V} (ha : G.Feasible A) (ht : G.terminals.Nonempty) (hj : 0 < j) :
    ∃ C, Uniform G hj (incidence A) C ∧ ∀ c : Cost V, c.value (incidence A) G.arcs = c.bill A := by
  choose C hc using fun i => represents ha ht _ (varying_wide G.terminals.card i hj)
  exact ⟨C,⟨Net.base_of_tree ha,fun i _ => hc i⟩,fun c => G.objective c ha.1⟩

def trials (G : Net V) (c : Cost V) (j : ℕ) (C : ℕ → Copy V) (i : ℕ) :=
  (C i).toAllocation.experiment G c j

def extract (G : Net V) (c : Cost V) (j : ℕ) (C : ℕ → Copy V) :=
  rounded G c (j+1) (trials G c j C) (batches G.terminals.card)

theorem projected (h : G.Base x) (c : Cost V) {C : ℕ → Copy V} (S : ℕ → Shape)
    (he : ∀ i, (S i).levels = j)
    (hp : ∀ i < batches G.terminals.card, (C i).Constraints G x (S i)) :
    G.Tree (extract G c j C) ∧
    c.bill (extract G c j C) ≤
      (((j:ℝ)+1) * (∑ i ∈ range (batches G.terminals.card), budget (S i) (discount i)) + 1) *
        c.value x G.arcs := by
  have hr : ∀ i < batches G.terminals.card, Regular G c (↑(j+1 : ℕ)) (trials G c j C i) := by
    intro i hi
    rw [trials,← he i]
    exact (hp i hi).rules.regular (hp i hi).live _
  obtain ⟨ht,hb⟩ := rounding (Nat.succ_pos j) hr h.feasible (batches_cover _)
    (h.objective c) (fun _ ht => h.shortcut c ht)
  refine ⟨ht,hb.trans ?_⟩
  rw [add_mul _ 1 (c.value x G.arcs),one_mul,mul_assoc,sum_mul,Nat.cast_succ]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i hi
  have hc := hp i (mem_range.mp hi)
  rw [trials,← he i,hc.rules.cost (S i).pos]
  exact hc.phi c (discount_pos i).le

/-- Theorem 12.1. One copy and the fixed branching factor. -/
theorem up {C : Copy V} (hk : 2 ≤ G.terminals.card) (hj : 0 < j)
    (h : Basic G hj x C) (c : Cost V) :
    G.Tree (extract G c j (fun _ => C)) ∧
    c.bill (extract G c j (fun _ => C)) ≤
      (((j:ℝ)+1) * (batches G.terminals.card * (2*j*
        (⌈(G.terminals.card:ℝ)^(j:ℝ)⁻¹⌉₊ : ℝ))) + 1) * c.value x G.arcs := by
  obtain ⟨ht,hb⟩ := projected (C:=fun _ => C) h.1 c (fun _ => fixed G.terminals.card hj)
    (fun _ => rfl) (fun _ _ => h.2)
  refine ⟨ht,hb.trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl) (h.1.objective c))⟩
  have he := sum_le_sum (s:=range (batches G.terminals.card))
    (fun i _ => fixed_budget G.terminals.card i hj)
  rw [sum_const,card_range,nsmul_eq_mul,inner_zero hk hj] at he
  exact he

omit [Fintype V] in
theorem cubic_scale (hk : 2 ≤ G.terminals.card) (hj : 0 < j) :
    1 ≤ (j:ℝ)^3 * (G.terminals.card:ℝ)^(j:ℝ)⁻¹ := by
  apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hj))
  rw [← scale_zero]
  exact (scale_one hj (batches_pos hk)).le

/-- Theorem 12.2. All copies use one projected arc vector. -/
theorem uniformup {C : ℕ → Copy V} (hk : 2 ≤ G.terminals.card) (hj : 0 < j)
    (h : Uniform G hj x C) (c : Cost V) :
    G.Tree (extract G c j C) ∧
    c.bill (extract G c j C) ≤ 25*(j:ℝ)^3*(G.terminals.card:ℝ)^(j:ℝ)⁻¹ * c.value x G.arcs := by
  obtain ⟨ht,hb⟩ := projected h.1 c (varying G.terminals.card hj) (fun _ => rfl) h.2
  refine ⟨ht,hb.trans (mul_le_mul_of_nonneg_right ?_ (h.1.objective c))⟩
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h3 := mul_le_mul_of_nonneg_left (total_budget G.terminals.card hj)
    (show (0:ℝ) ≤ j+1 by positivity)
  have h4 := mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ 2*j by linarith)
    (show 0 ≤ 12*(j:ℝ)^2*(G.terminals.card:ℝ)^(j:ℝ)⁻¹ by positivity)
  linarith only [h3,h4,cubic_scale hk hj]

end DirectedSteiner.Rounding
