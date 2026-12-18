import DirectedSteiner.Clique.Parameters

/-! The alphabet product, terminal count and inverse error threshold.
The selected d₀ makes the product over h stages exactly 2^(2m). -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


variable {N q : ℕ} (G : Graph N)

abbrev Symbols (N q : ℕ) := Input q (blocks N q) (side q)
abbrev Alphabet (N q : ℕ) := Output q (blocks N q) (side q)
abbrev Tests (N q : ℕ) := Question (blocks N q) (side q)
abbrev Answers (N q : ℕ) := Response (blocks N q) q
abbrev Sinks (N q : ℕ) := Terminal (height q) (Alphabet N q) (Tests N q)
abbrev Vertices (q : ℕ) := Protocol.Node (G.Choices (q:=q)) (Symbols N q) (Alphabet N q) (Tests N q)
abbrev Arcs (q : ℕ) := Vertices G q × Vertices G q

def reduction (q : ℕ) := game (labeling N q) G q

theorem reduction_laws (p : Large N q) :
    (reduction G q).Laws (delta (blocks N q)) (delta (blocks N q)) := by
  let : NeZero (side q) := ⟨(side_pos p.min).ne'⟩
  exact laws _ G p.min p.nonzero (separated p)

theorem test_size (N q : ℕ) : Fintype.card (Tests N q) ≤ words N q := by
  rw [questions,words,width,mul_comm (blocks N q),pow_mul,← sq]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem response_size (p : Large N q) : Fintype.card (Answers N q) ≤ words N q := by
  rw [responses,words,width,mul_comm (blocks N q)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
    ((q_side p.min).trans (Nat.le_self_pow (by decide) _)))

theorem product_size (N q : ℕ) :
    Fintype.card (Alphabet N q) ^ height q = words N q ^ 2 := by
  rw [outputs,words,width,← pow_mul,← pow_mul]
  congr 1
  unfold side
  ring

theorem states_size (N q : ℕ) :
    Fintype.card (Symbols N q) ^ height q = words N q ^ 4 := by
  rw [inputs,← pow_mul,mul_comm 2,pow_mul,product_size,← pow_mul]

theorem tests_pos (p : Large N q) : 0 < Fintype.card (Tests N q) := by
  rw [questions]
  have := side_pos p.min
  positivity

theorem terminals (p : Large N q) :
    words N q ^ 2 ≤ Fintype.card (Sinks N q) ∧
    Fintype.card (Sinks N q) ≤ words N q ^ 3 := by
  rw [Protocol.count_terminals,product_size]
  exact ⟨Nat.le_mul_of_pos_left _ (tests_pos p),
    (Nat.mul_le_mul_right _ (test_size N q)).trans_eq (pow_succ' _ _).symm⟩

theorem error_floor (p : Large N q) :
    1 / (Fintype.card (Sinks N q):ℝ) ≤ delta (blocks N q) := by
  have h₀ := ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (terminals p).1)
  have h : blocks N q ≤ width N q := Nat.le_mul_of_pos_right _ (pow_pos (side_pos p.min) _)
  have h₁ : two ((blocks N q:ℝ)/8) ≤ Fintype.card (Sinks N q) := by
    calc
      _ ≤ two (width N q) := two_mono.monotone (by
        have hh : (blocks N q:ℝ) ≤ width N q := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α:=ℝ) (blocks N q)])
      _ = (words N q:ℝ) := by rw [words,two_nat,Nat.cast_pow,Nat.cast_ofNat]
      _ ≤ _ := Nat.cast_le.mpr h₀
  rw [delta,neg_div,two_neg]
  exact one_div_le_one_div_of_le (two_pos _) h₁ |>.trans_eq (one_div _)

theorem terminals_lower (p : Large N q) :
    N ≤ Fintype.card (Sinks N q) :=
  p.alphabet.trans ((Nat.le_self_pow (by decide) _).trans (terminals p).1)

set_option synthInstance.maxSize 1024 in
theorem graph_lower (p : Large N q) :
    N ≤ Fintype.card (Vertices G q) ∧ N ≤ Fintype.card (reduction G q).UnitNode :=
  ⟨(terminals_lower p).trans (Fintype.card_le_of_injective _ (reduction G q).graph.term.injective),
   (terminals_lower p).trans (Fintype.card_le_of_injective _ (reduction G q).unitGraph.term.injective)⟩

end DirectedSteiner.Clique
