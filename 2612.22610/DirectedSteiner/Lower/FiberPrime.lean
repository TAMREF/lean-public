import DirectedSteiner.Lower.FiberChoice
import DirectedSteiner.Lower.AvoidPrime

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Filter
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def admissible (n b : ℕ) := 2*b ≤ n ∧ (4*n+1)^4 < 2^b

def GoodPrime (n p : ℕ) :=
  Nat.Prime p ∧ 2^n < p ∧ p ≤ 2^(10*n) ∧
  ∀ b, admissible n b → ∃ w : Key b (4*n+1),
    ∀ r : ZMod (4*n+1), ¬ p ∣ (gram (b/128) w r).det.natAbs

private theorem modulus_bound (hn : 5 ≤ n) : 4*n+1 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem product_exponent (hn : 5 ≤ n) (hc : m ≤ (n+1)*(4*n+1)) :
    (n+1)*2*2^n*m ≤ 2^(4*n) := by
  have hh := modulus_bound hn
  have hb : (n+1)*2 ≤ 2^n := by omega
  have ha : n+1 ≤ 2^n := by omega
  calc
    _ ≤ (2^n*2^n)*(2^n*2^n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) (hc.trans (Nat.mul_le_mul ha hh))
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega

private theorem determinant_cost (hn : 5 ≤ n)
    (w : ∀ b, Key b (4*n+1)) (A : Finset (ℕ × ZMod (4*n+1)))
    (ha : ∀ a ∈ A, a.1 ≤ n) (hc : A.card ≤ (n+1)*(4*n+1)) :
    (∏ a ∈ A, (gram (a.1/128) (w a.1) a.2).det.natAbs) ≤ 2^(2^(4*n)) := by
  calc
    _ ≤ ∏ _a ∈ A, 2^((n+1)*2*2^n) := by
      apply Finset.prod_le_prod
      intro a h
      apply (det_upper (w a.1) a.2 (a.1/128)).trans
      apply Nat.pow_le_pow_right (by decide)
      have hab := ha a h
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hab)
    _ ≤ _ := by
      rw [prod_const,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (product_exponent hn hc)

theorem choose_field : ∀ᶠ n : ℕ in atTop, ∃ p, GoodPrime n p := by
  filter_upwards [prime_avoiding,eventually_ge_atTop (5:ℕ)] with n avoid hn
  have keys (b : ℕ) : ∃ w : Key b (4*n+1), admissible n b →
      ∀ r : ZMod (4*n+1), (gram (b/128) w r).det ≠ 0 := by
    by_cases hb : admissible n b
    · obtain ⟨w,hw⟩ := fiber_choice (m:=4*n+1) (Nat.mul_div_le b 128) hb.2
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => (hb h).elim⟩
  choose w hw using keys
  let B := (range (n+1)).filter (admissible n)
  let A := B ×ˢ (univ : Finset (ZMod (4*n+1)))
  let f (a : ℕ × ZMod (4*n+1)) := (gram (a.1/128) (w a.1) a.2).det.natAbs
  have hp : 0 < ∏ a ∈ A, f a := by
    apply Finset.prod_pos
    intro a ha
    exact Int.natAbs_pos.mpr (hw a.1 (mem_filter.mp (mem_product.mp ha).1).2 a.2)
  have ha : ∀ a ∈ A, a.1 ≤ n := fun _ h =>
    mem_range_succ_iff.mp (mem_filter.mp (mem_product.mp h).1).1
  have hc : A.card ≤ (n+1)*(4*n+1) := by
    rw [show A = B ×ˢ univ from rfl,card_product,card_univ,ZMod.card]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_range _))
  obtain ⟨p,hprime,hlo,hhi,hp'⟩ := avoid (∏ a ∈ A, f a) hp (determinant_cost hn w A ha hc)
  refine ⟨p,hprime,hlo,hhi,fun b hb => ⟨w b,fun r hd => hp' (hd.trans ?_)⟩⟩
  have hle : b ≤ n := by have := hb.1; omega
  have hmem : (b,r) ∈ A := mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range_succ_iff.mpr hle,hb⟩,mem_univ _⟩
  change f (b,r) ∣ ∏ a ∈ A, f a
  exact dvd_prod_of_mem f hmem

end DirectedSteiner.Fixed.Odd.Construction
