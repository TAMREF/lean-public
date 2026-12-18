import DirectedSteiner.SAT.Parameters
import DirectedSteiner.Tradeoff.Target

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def paddedLength (s : ℕ) := ⌈(8*(s:ℝ))^((32:ℝ)/33)⌉₊
def cliqueOrder (L : ℕ) := ⌈(L:ℝ)^((1:ℝ)/32)⌉₊

private theorem pad_room {s q L : ℕ} (hq : 2 ≤ q) (hql : q ≤ L) (hl : 24 ≤ L)
    (hs : 8*s ≤ q*L) : q * 2^(3*blocks s q) ≤ 2^L := by
  have hb : q * blocks s q ≤ s+q := (Nat.mul_div_le (s+q-1) q).trans (Nat.sub_le ..)
  have hd : 8*blocks s q ≤ L+8 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    rw [mul_left_comm q 8,mul_add]
    omega
  let d := L - 3*blocks s q
  have hd' : d-1+1 = d := by unfold d; omega
  have hq' : q ≤ 2^d := calc
    q ≤ 2*d := by unfold d; omega
    _ ≤ 2*2^(d-1) := Nat.mul_le_mul_left _ (by have := Nat.lt_two_pow_self (n:=d-1); omega)
    _ = 2^d := by rw [← pow_succ',hd']
  apply (Nat.mul_le_mul_right _ hq').trans_eq
  rw [← pow_add,show d+3*blocks s q = L by unfold d; omega]

theorem padded_fit : ∀ᶠ s : ℕ in atTop,
    let L := paddedLength s
    let q := cliqueOrder L
    2 ≤ q ∧ 8*s ≤ q*L ∧ q * 2^(3*blocks s q) ≤ 2^L := by
  have ht : Tendsto paddedLength atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0 < (32:ℝ)/33)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8)))
  filter_upwards [ht.eventually (eventually_ge_atTop 24)] with s hl
  intro L q
  change 24 ≤ L at hl
  have hl' : 1 < (L:ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hq : (L:ℝ)^((1:ℝ)/32) ≤ q := Nat.le_ceil _
  have hq' : 2 ≤ q := by
    have h : 1 < (q:ℝ) := (Real.one_lt_rpow hl' (by norm_num)).trans_le hq
    exact_mod_cast h
  have hql : q ≤ L :=
    Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hl'.le
      (by norm_num : (1:ℝ)/32 ≤ 1)).trans_eq (Real.rpow_one _))
  have hs : 8*s ≤ q*L := by
    have hlen : (8*(s:ℝ))^((32:ℝ)/33) ≤ L := Nat.le_ceil _
    have h : 8*(s:ℝ) ≤ (q:ℝ)*L := calc
      _ = ((8*(s:ℝ))^((32:ℝ)/33))^((1:ℝ)/32+1) := by
        rw [← Real.rpow_mul (by positivity),show (32:ℝ)/33 * (1/32+1) = 1 by norm_num,
          Real.rpow_one]
      _ ≤ (L:ℝ)^((1:ℝ)/32+1) := Real.rpow_le_rpow (by positivity) hlen (by norm_num)
      _ = (L:ℝ)^((1:ℝ)/32)*L := by rw [Real.rpow_add (by positivity),Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
    exact_mod_cast h
  exact ⟨hq',hs,pad_room hq' hql hl hs⟩

end DirectedSteiner.SAT.Decide
