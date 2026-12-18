import DirectedSteiner.Lower.ShortDesign
import DirectedSteiner.Lower.CompactEstimate

noncomputable section
open Finset
open DirectedSteiner.SAT DirectedSteiner.SAT.Short
open scoped Classical
namespace DirectedSteiner.Fixed.Compact

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {a b : ℕ}

private theorem compact_positions {s : ℕ} (hs : 2 ≤ s) {K : Type} [Fintype K]
    (E : K ≃ (Fin (bits s) → Bit)) :
    let J := SAT.Index K (bits s) (bits s)
    2 ≤ Fintype.card J ∧ Fintype.card J ≤ Lower.compactTable s := by
  intro J
  let n := bits s
  have hn : 2 ≤ n := bits_lower (by omega)
  have hp : 0 < n := by omega
  have hj : Fintype.card J = (2^n)^n*n := by
    unfold J
    rw [Fintype.card_prod, points, Fintype.card_fin, field_size E]
  rw [hj]
  refine ⟨hn.trans (Nat.le_mul_of_pos_left _ (by positivity)),?_⟩
  apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=n)).le).trans
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change n*n+n ≤ n^64
  apply le_trans _ (Nat.pow_le_pow_right hp (by decide : 3 ≤ 64))
  have he := Nat.mul_le_mul_right (n*n) hn
  have hf : n ≤ n*n := Nat.le_mul_of_pos_left _ hp
  rw [pow_succ',sq]
  omega
theorem models (src : Fixed.Compact.Source a b) :
    ∃ A : ℝ, 0 < A ∧ ∀ s U : ℕ, 2 ≤ s → 0 < U → 2*(bits s*2*U) ≤ order s →
      ∃ B : Model s U, Fixed.Compact.Fraction B.B a b ∧
        Lower.compactCost s B.B.z ≤ Lower.rapidLoss A s := by
  obtain ⟨C,hC,readers⟩ := src
  obtain ⟨A,hA,estimate⟩ := Lower.compact_estimate C hC
  refine ⟨A,hA,?_⟩
  intro s U hs hu hw
  have hd := bits_lower (show 0 < s by omega)
  let K := GaloisField 2 (bits s)
  let _ : Fintype K := Fintype.ofFinite K
  let basis := Module.finBasisOfFinrankEq (ZMod 2) K
    (GaloisField.finrank 2 (by omega : bits s ≠ 0))
  let E : K ≃ (Fin (bits s) → Bit) := basis.equivFun.toEquiv
  let J := SAT.Index K (bits s) (bits s)
  obtain ⟨hJ,hJ'⟩ := compact_positions hs E
  obtain ⟨B,hf,hz⟩ := readers J hJ
  let N : SAT.Nodes K (bits s * 2) U := SAT.Nodes.build (by positivity) hu
    (by rw [field_size E]; exact hw)
  refine ⟨⟨K,inferInstance,inferInstance,inferInstance,E,N,B⟩, hf, ?_⟩
  exact estimate s (Fintype.card J) B.z hs hJ hJ' hz

end DirectedSteiner.Fixed.Compact
