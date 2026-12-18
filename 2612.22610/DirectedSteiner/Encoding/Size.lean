import DirectedSteiner.Encoding.Matching
import Mathlib.Data.Nat.Choose.Bounds

/-! A dimension bound in integers. Enumerating the index set or all
coordinates takes polynomially many items, even if candidate indices
above M are discarded. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


variable {a M P : ℕ}

theorem predecessor (hM : 4 ≤ M) : (base M-1)^(base M-1) ≤ M := by
  have ha := base_min M
  by_cases hb : base M = 2
  · rw [hb]; norm_num; omega
  have hn := Nat.find_min (enough M) (show base M-1 < base M by omega)
  exact le_of_not_gt fun h => hn ⟨by omega,h.le⟩

theorem indices (hM : 4 ≤ M) : base M ^ base M ≤ M^4 := by
  have ha := base_min M
  by_cases hb : base M = 2
  · rw [hb]
    exact (show 2^2 ≤ M by omega).trans (Nat.le_self_pow (by decide) _)
  have hs : 2 ≤ base M-1 := by omega
  have he : base M ≤ (base M-1)^2 := by
    rw [sq]
    exact (show base M ≤ 2*(base M-1) by omega).trans (Nat.mul_le_mul_right _ hs)
  calc
    _ ≤ ((base M-1)^2) ^ (2*(base M-1)) :=
      (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = ((base M-1)^(base M-1))^4 := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left (predecessor hM) _

theorem size_chunk (ha : 2 ≤ a) (P : ℕ) : Fintype.card (Chunk a P) ≤ a^(3*P) := by
  have hx : 0 < a := by omega
  rw [chunk_size]
  calc
    _ ≤ ∑ _ ∈ range P, (a^2)^P := by
      apply sum_le_sum
      intro j hj
      exact (Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_right (by positivity) (mem_range.mp hj).le)
    _ = P * (a^2)^P := by rw [sum_const,card_range,smul_eq_mul]
    _ ≤ a^P * (a^2)^P := Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha _))
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem pp_small {p : ℕ} (hp : 1 < p) (ht : p ≤ 3) (ha : 2 ≤ a) :
    primePower p a ≤ 6*Nat.sqrt a := by
  have hs := Nat.sqrt_pos.mpr (show 0 < a by omega)
  exact (pp_upper hp (by omega)).trans ((Nat.mul_le_mul_right _ ht).trans (by omega))

theorem dimension (ha : 2 ≤ a) :
    Fintype.card (Coords a) ≤ a^(19*Nat.sqrt a) := by
  have hv : 0 < a := by omega
  have hs := Nat.sqrt_pos.mpr hv
  have h (p : ℕ) (hp : 1 < p) (ht : p ≤ 3) :
      Fintype.card (Chunk a (primePower p a)) ≤ a^(18*Nat.sqrt a) :=
    (size_chunk ha _).trans (Nat.pow_le_pow_right hv (by have := pp_small hp ht ha; omega))
  rw [Fintype.card_sum]
  apply (Nat.add_le_add (h 2 (by decide) (by decide)) (h 3 (by decide) le_rfl)).trans
  rw [← two_mul,show 19*Nat.sqrt a = Nat.sqrt a + 18*Nat.sqrt a by omega,pow_add]
  exact Nat.mul_le_mul_right _ (ha.trans (Nat.le_self_pow hs.ne' _))

theorem enumerable (hM : 4 ≤ M) : Fintype.card (Dimensions M) ≤ M^76 := by
  have ha := base_min M
  have hs : Nat.sqrt (base M) ≤ base M :=
    (Nat.le_mul_of_pos_left _ (Nat.sqrt_pos.mpr (by omega))).trans (Nat.sqrt_le _)
  apply (dimension ha).trans
  calc
    _ ≤ base M^(19*base M) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hs)
    _ = (base M^base M)^19 := by rw [mul_comm 19,pow_mul]
    _ ≤ (M^4)^19 := Nat.pow_le_pow_left (indices hM) _
    _ = _ := (pow_mul ..).symm

end DirectedSteiner.Encoding
