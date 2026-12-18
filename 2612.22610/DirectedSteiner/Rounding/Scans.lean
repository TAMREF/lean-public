import DirectedSteiner.Rounding.Size
import Mathlib.Tactic.GCongr

/-! Iteration and summary scan accounting. A pass computes descendant masses bottom up, chooses one winning label per prefix and accumulates charges over at most j ancestors per leaf. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type} [Fintype V] {G : Net V} {j : ℕ}

def optimizationScans (G : Net V) (j : ℕ) :=
  (MW.time j G.terminals.card (Fintype.card V)+1) * (Fintype.card V+1) *
    (G.terminals.card+1) * (j+1) * indices V j

def scans (G : Net V) (c : Cost V) (j : ℕ) :=
  ∑ i ∈ range (batches G.terminals.card),
    (optimizationScans G j + (j+1)*(fastTrial G c j i).visits)

def perPass (n : ℕ) :=
  (MW.time n n n+1)*(n+1)*(n+1)*(n+1)*(n+1) + (n+1)*(6*(n+1)*(1+n*(n+2)))

theorem scans_le (hj : j ≤ batches G.terminals.card) (c : Cost V) :
    scans G c j ≤ (Fintype.card V * perPass (Fintype.card V)) * Fintype.card V^j := by
  let : Nonempty V := ⟨G.root⟩
  let n := Fintype.card V
  have hm : batches G.terminals.card ≤ n := batches_le G
  have hk : G.terminals.card ≤ n := card_le_univ _
  have hd : j ≤ n := hj.trans hm
  have ht : MW.time j G.terminals.card n ≤ MW.time n n n := by
    unfold MW.time MW.denominator
    gcongr
  apply le_trans _ (show (∑ _i ∈ range (batches G.terminals.card), perPass n*n^j) ≤
      (n*perPass n)*n^j by rw [sum_const,card_range,smul_eq_mul,mul_assoc n]; gcongr)
  apply sum_le_sum
  intro i _
  rw [perPass,add_mul _ _ (n^j)]
  apply Nat.add_le_add
  · rw [mul_assoc _ (n+1) (n^j)]
    have hl : indices V j ≤ (n+1)*n^j := (layers _).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hd _))
    unfold optimizationScans
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.add_le_add_right ht _) le_rfl) (Nat.add_le_add_right hk _))
      (Nat.add_le_add_right hd _)) hl
  · rw [mul_assoc (n+1) _ (n^j)]
    apply Nat.mul_le_mul (Nat.add_le_add_right hd _)
    apply ((trained G c j i).work G c j).trans
    change (6*(j+1)*(1+j*(n+2)))*n^j ≤ _
    gcongr

end DirectedSteiner.Rounding
