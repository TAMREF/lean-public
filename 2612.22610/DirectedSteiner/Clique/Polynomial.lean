import DirectedSteiner.Clique.Size

/-! A uniform polynomial for both the normalized graph and its
unit-cost version. The exponent is independent of the clique size. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


set_option synthInstance.maxSize 1024

theorem sum_power {n a b k : ℕ} (hn : 2 ≤ n) (ha : a ≤ n^k) (hb : b ≤ n^k) :
    a+b ≤ n^(k+1) := by
  rw [pow_succ']
  exact (Nat.add_le_add ha hb).trans ((two_mul _).symm.trans_le
    (Nat.mul_le_mul_right _ hn))

theorem port_size {n : ℕ} (hn : 3 ≤ n) : Ports.sizeBound n ≤ n^10 := by
  have h1 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have h2 : 2*n+2 ≤ n^2 := by nlinarith
  have hf : Ports.factor n ≤ n^5 :=
    (Nat.mul_le_mul (show 2*n+1 ≤ n^2 by omega)
      (sum_power (by omega) h1 le_rfl)).trans_eq (pow_add n 2 3).symm
  have hp : 2*n ≤ n^6 := (show 2*n ≤ n^2 by omega).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hs : 2*n + Ports.factor n*n ≤ n^7 :=
    sum_power (by omega) hp ((Nat.mul_le_mul_right _ hf).trans_eq (pow_succ n 5).symm)
  apply sum_power (show 2 ≤ n by omega) (k:=9)
  · apply (Nat.mul_le_mul_left n h2).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · exact (Nat.mul_le_mul_left (n^2) hs).trans_eq (pow_add n 2 7).symm

private theorem state_poly {h x n k : ℕ} (hn : 3 ≤ n) (hh : h+1 ≤ n) (hx : x ≤ n)
    (hk : k ≤ n^3) :
    (h+1)*n^4 + (h*(n^4*x^2) + k*(2*h+1)) ≤ n^9 := by
  have hp : 0 < n := by omega
  have ht : 2*h+1 ≤ n^2 := by nlinarith
  have h₂ : 2 ≤ n := by omega
  apply sum_power h₂ (k:=8)
  · apply (Nat.mul_le_mul_right _ hh).trans
    rw [← pow_succ']; exact Nat.pow_le_pow_right hp (by decide)
  apply sum_power h₂ (k:=7)
  · apply (Nat.mul_le_mul (show h ≤ n by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2))).trans_eq
    rw [← pow_add,← pow_succ']
  · apply (Nat.mul_le_mul hk ht).trans
    rw [← pow_add]; exact Nat.pow_le_pow_right hp (by decide)

variable {N q : ℕ} (G : Graph N)

theorem generated (p : Large N q) :
    Fintype.card (Vertices G q) ≤ words N q^9 := by
  have hi : 0 < Fintype.card (Symbols N q) := by
    rw [inputs,outputs]; positivity
  apply (Protocol.vertices_bound (W:=Alphabet N q) (C:=Tests N q) (V:=G.Choices (q:=q))
    (fun _ => G.edge_count) hi).trans
  rw [states_size]
  exact state_poly (p.input.trans p.alphabet) p.height_bound p.alphabet (terminals p).2

def degree : ℕ := 3060

set_option exponentiation.threshold 4096 in
theorem graph_size (p : Large N q) :
    N ≤ Fintype.card (Vertices G q) ∧ Fintype.card (Vertices G q) ≤ N^306 ∧
    N ≤ Fintype.card (reduction G q).UnitNode ∧
    Fintype.card (reduction G q).UnitNode ≤ N^degree := by
  obtain ⟨ha,hb⟩ := graph_lower G p
  have hu : Fintype.card (Vertices G q) ≤ N^306 :=
    (generated G p).trans ((Nat.pow_le_pow_left p.scan_bound 9).trans_eq (pow_mul N 34 9).symm)
  have : Nonempty (Tests N q) := Fintype.card_pos_iff.mp (tests_pos p)
  have hh := Protocol.bounded (reduction_laws G p)
  refine ⟨ha,hu,hb,hh.2.1.trans ?_⟩
  exact (port_size (p.input.trans ha)).trans
    ((Nat.pow_le_pow_left hu 10).trans_eq (pow_mul N 306 10).symm)

end DirectedSteiner.Clique
