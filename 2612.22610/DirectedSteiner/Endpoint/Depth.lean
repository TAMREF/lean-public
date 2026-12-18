import DirectedSteiner.Endpoint.Size
import DirectedSteiner.Rounding.Geometric

/-! An integer test for the prescribed depth. Rounding up to a whole number of blocks increases the available depth to at most twice the original. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

def depth (k : ℕ) := ⌈Real.logb (3/2) (2*(k:ℝ))⌉₊
def groups (k s : ℕ) := (depth k+s-1)/s

variable {k n s : ℕ}

theorem depth_test (hk : 0 < k) :
    depth k ≤ n ↔ 2*k*2^n ≤ 3^n := by
  rw [depth,Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
    Real.rpow_natCast,div_pow,le_div_iff₀ (by positivity)]
  norm_cast

theorem depth_pos (hk : 0 < k) : 0 < depth k := by
  by_contra! h
  have he := (depth_test hk).mp h
  rw [pow_zero,pow_zero] at he
  omega

theorem blocks (hs : 0 < s) : depth k ≤ s*groups k s := by
  have hh := Nat.lt_mul_div_succ (depth k+s-1) hs
  rw [Nat.mul_succ] at hh
  unfold groups
  omega

theorem blocks_le (hs : s ≤ depth k) : s*groups k s ≤ 2*depth k := by
  have hh := Nat.mul_div_le (depth k+s-1) s
  unfold groups
  omega

theorem groups_pos (hk : 0 < k) (hs : 0 < s) : 0 < groups k s := by
  have hh := blocks (k:=k) hs
  have hd := depth_pos hk
  by_contra! h
  rw [show groups k s = 0 by omega,mul_zero] at hh
  omega

theorem depth_pow (hk : 0 < k) : 2^depth k ≤ 2*(2*k)^2 := by
  obtain ⟨a,he⟩ := Nat.exists_eq_succ_of_ne_zero (depth_pos hk).ne'
  have hl : 3^a < 2*k*2^a :=
    lt_of_not_ge (fun h => (show ¬depth k ≤ a by omega) ((depth_test hk).mpr h))
  rw [he,pow_succ']
  apply Nat.mul_le_mul_left
  apply le_of_mul_le_mul_right _ (show 0 < (2^a)^2 by positivity)
  calc
    2^a*(2^a)^2 = 8^a := by rw [← pow_mul, Nat.mul_comm a 2,pow_mul,← mul_pow]; norm_num
    _ ≤ 9^a := Nat.pow_le_pow_left (by decide) _
    _ = (3^a)^2 := by rw [← pow_mul, Nat.mul_comm a 2,pow_mul]; norm_num
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hl.le _

theorem fan_bound (hk : 0 < k) (hn : k ≤ n) :
    fan n (2*depth k) ≤ (n+1)^12 := by
  have hb : 2 ≤ n+1 := by omega
  have hd : 2^depth k ≤ (n+1)^5 := by
    apply (depth_pow hk).trans
    rw [show 2*(2*k)^2 = 2^3*k^2 by ring,show (n+1)^5 = (n+1)^3*(n+1)^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb 3) (Nat.pow_le_pow_left (by omega) 2)
  have hx : 2^(2*depth k) ≤ (n+1)^10 := by
    rw [Nat.mul_comm 2,pow_mul,show (n+1)^10 = ((n+1)^5)^2 by ring]
    exact Nat.pow_le_pow_left hd 2
  have h1 : 2+n ≤ (n+1)^10 := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 2 ≤ 10))
    nlinarith
  rw [fan]
  calc
    _ ≤ (n+1)^10 + n*(n+1)^10 := Nat.add_le_add h1 (Nat.mul_le_mul_left _ hx)
    _ = (n+1)^11 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem volume_bound (hk : 0 < k) (hn : k ≤ n) (hs : 0 < s) :
    volume n (2*depth k) s (groups k s) ≤ (n+1)^(48*2^s*groups k s) := by
  apply (Nat.pow_le_pow_left (fan_bound hk hn) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have h := Nat.le_mul_of_pos_right (2^s) (groups_pos hk hs)
  rw [Nat.mul_succ, mul_assoc 48]
  rw [mul_assoc 2] 
  omega

end DirectedSteiner.Rounding.Endpoint
