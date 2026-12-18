import DirectedSteiner.Lower.PublicPolynomial
import DirectedSteiner.Fixed.Carries

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {L A : Type} [Fact p.Prime]

abbrev Next (n : ℕ) (L : Type) := L ⊕ (Fin n × L × Fin (10*n))
abbrev Fresh (n p : ℕ) (L : Type) := Fin n → L → ZMod p

def nextGen (n p : ℕ) (g : L → A → Bool) : Next n L → (A × Fresh n p L) → Bool
  | .inl i, s => g i s.1
  | .inr (i,l,j), s => decide (Integer.digit 2 (s.2 i l).val j.val = 1)

private theorem digit_expand (z k : ℕ) :
    (∑ j : Fin k, 2^j.val * Integer.digit 2 z j.val) + 2^k * (z/2^k) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Integer.split 2 z k,mul_add,← mul_assoc,← pow_succ,← add_assoc] at ih
    exact ih

private theorem digit_cast (z j : ℕ) :
    bitVal (K:=ZMod p) (decide (Integer.digit 2 z j = 1)) =
      (Integer.digit 2 z j : ZMod p) := by
  have h : Integer.digit 2 z j < 2 := Nat.mod_lt _ (by decide)
  rcases (show Integer.digit 2 z j = 0 ∨ Integer.digit 2 z j = 1 by omega) with he|he <;>
    simp [he,bitVal]

theorem pad_degree (hp : p ≤ 2^(10*n)) (g : L → A → Bool) (i : Fin n) (l : L) :
    (fun s : A × Fresh n p L => s.2 i l) ∈ degSpace (gens (ZMod p) (nextGen n p g)) 1 := by
  have he : (fun s : A × Fresh n p L => s.2 i l) =
      ∑ j : Fin (10*n), (2:ZMod p)^j.val •
        gens (ZMod p) (nextGen n p g) (.inr (i,l,j)) := by
    funext s
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,gens,nextGen,digit_cast]
    have hz := digit_expand (s.2 i l).val (10*n)
    rw [Nat.div_eq_of_lt ((s.2 i l).val_lt.trans_le hp),mul_zero,add_zero] at hz
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val]
      using congrArg (fun z : ℕ => (z:ZMod p)) hz.symm
  rw [he]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (deg_var _)

end DirectedSteiner.Fixed.Odd.Construction
