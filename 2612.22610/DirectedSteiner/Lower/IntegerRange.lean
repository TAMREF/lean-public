import DirectedSteiner.Lower.CompactEstimate
import DirectedSteiner.Fixed.Realized

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Compact
open Filter Lower Transfer
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def dim (p : ℕ) := SAT.bits (p^4)
def factor (p : ℕ) := 68*(dim p*2+1)^2

private theorem integer_loss {x d L : ℕ} (hx : 100 ≤ x) (hd : d ≤ 4*x) (hl : L ≤ 88*x)
    (z : ℕ) : loss d L (68*(d*2+1)^2) z ≤ x^256 * (1+z) := by
  have hx' : 0 < x := by omega
  have hxx : 100*x ≤ x^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx
  have hd' : d ≤ x^2 := by omega
  have hl' : L ≤ x^2 := by omega
  have hμ : 68*(d*2+1)^2 ≤ x^5 := calc
    _ ≤ x*(x^2)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring
  have h₀ : 2 + d*L + 68*(d*2+1)^2*L ≤ x^256 := calc
    _ ≤ 2 + x^2*x^2 + x^5*x^2 := by gcongr
    _ ≤ 3*x^7 := by
      have h4 : x^4 ≤ x^7 := Nat.pow_le_pow_right hx' (by decide)
      have h7 : x ≤ x^7 := Nat.le_self_pow (by decide) _
      linarith only [h4,h7,hx]
    _ ≤ x*x^7 := Nat.mul_le_mul_right _ (by omega)
    _ = x^8 := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hx' (by decide)
  have h₁ : 68*(d*2+1)^2*L*(8*L) ≤ x^256 := calc
    _ ≤ x^5*x^2*(x*x^2) := Nat.mul_le_mul (Nat.mul_le_mul hμ hl') (Nat.mul_le_mul (by omega) hl')
    _ = x^10 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hx' (by decide)
  unfold loss
  rw [mul_add (x^256),mul_one,mul_comm (x^256) z]
  exact Nat.add_le_add h₀ (Nat.mul_le_mul_left z h₁)

private theorem integer_table {x d q : ℕ} (hx : 100 ≤ x) (hd : d ≤ 4*x)
    (hq : q^2 ≤ 2^(88*x)) : (q^2)^d * fieldBits q ≤ 2^(x^64) := by
  have hx' : 0 < x := by omega
  have hxx : 100*x ≤ x^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx
  have hL : fieldBits q ≤ q^2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ (q^2)^d * q^2 := Nat.mul_le_mul_left _ hL
    _ = (q^2)^(d+1) := (pow_succ ..).symm
    _ ≤ (2^(88*x))^(d+1) := Nat.pow_le_pow_left hq _
    _ = 2^(88*x*(d+1)) := (pow_mul ..).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ x^2*x^2 := Nat.mul_le_mul (by omega) (by omega)
        _ = x^4 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hx' (by decide)

theorem integer_range :
    ∀ᶠ p : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ 4*p*p^40 < q ∧ q ≤ 8*p*p^40 ∧
      8*(dim p*2+1) ≤ q-1 ∧ 0 < fieldBits q ∧ p^4 ≤ 2^dim p ∧
      2 ≤ (q^2)^dim p * fieldBits q ∧
      (q^2)^dim p * fieldBits q ≤ compactTable p ∧
      ∀ z, loss (dim p) (fieldBits q) (factor p) z ≤ compactCost p z := by
  filter_upwards [eventually_ge_atTop (100:ℕ),
    SAT.bits_top.eventually (eventually_ge_atTop (100:ℝ))] with p hp hx
  have hp' : 0 < p := by omega
  have hb : 100 ≤ SAT.bits p := by exact_mod_cast hx
  obtain ⟨q,hq,hl,hu⟩ := Integer.prime hp' (show 0 < p^40 by positivity)
  have hp4 : 4*p ≤ 2^SAT.bits p := SAT.order_lower p
  have hd : dim p ≤ 4*SAT.bits p := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 4 (SAT.bits p),pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left hp4 _)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have hq' : q^2 ≤ 2^(88*SAT.bits p) := by
    have hq44 : q ≤ p^44 := calc
      _ ≤ 8*p*p^40 := hu
      _ ≤ p^3*p*p^40 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((show 8 ≤ p by omega).trans (Nat.le_self_pow (by decide) _)))
      _ = _ := by ring
    calc
      _ ≤ (p^44)^2 := Nat.pow_le_pow_left hq44 _
      _ = p^88 := (pow_mul ..).symm
      _ ≤ (2^SAT.bits p)^88 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by rw [← pow_mul,mul_comm (SAT.bits p)]
  have hq₂ : 4 ≤ q^2 := Nat.pow_le_pow_left hq.two_le 2
  have hL : 0 < fieldBits q := Nat.clog_pos (by decide) (by omega : 1 < q^2)
  have hd' : 2 ≤ dim p := SAT.bits_lower (by positivity)
  refine ⟨q,hq,hl,hu,?_,hL,?_,?_,integer_table hb hd hq',integer_loss hb hd
    (Nat.clog_le_of_le_pow hq')⟩
  · have hb' : SAT.bits p ≤ 4*p := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h₁ : 100 ≤ p^40 := hp.trans (Nat.le_self_pow (by decide) _)
    have h₂ := Nat.mul_le_mul_left (4*p) h₁
    omega
  · exact (show p^4 ≤ 4*p^4 by omega).trans (SAT.order_lower _)
  · exact (show 2 ≤ q^2 by omega).trans ((Nat.le_self_pow (by omega : dim p ≠ 0) _).trans
      (Nat.le_mul_of_pos_right _ hL))

end DirectedSteiner.Fixed.Compact
