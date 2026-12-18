import DirectedSteiner.SAT.Formula
import Mathlib.Data.Nat.Log

/-! Integer roundings for the curve construction. The two roots are
least positive integers satisfying the corresponding power inequality. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


def bits (s : ℕ) := Nat.clog 2 (4*s)
def order (s : ℕ) := 2^bits s

theorem order_lower (s : ℕ) : 4*s ≤ order s := Nat.le_pow_clog (by decide) _

theorem bits_lower {s : ℕ} (hs : 0 < s) : 2 ≤ bits s :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega : 2^1 < 4*s)

theorem order_upper {s : ℕ} (hs : 0 < s) : order s < 8*s := by
  have hb := bits_lower hs
  have hx : 2^(bits s-1) < 4*s := Nat.pow_pred_clog_lt_self 2 (by omega)
  unfold order
  rw [← Nat.sub_add_cancel (show 1 ≤ bits s by omega),pow_succ]
  omega

theorem enough (n a : ℕ) (ha : 0 < a) : ∃ x : ℕ, 0 < x ∧ n ≤ x^a :=
  ⟨n+1,by omega,(Nat.le_succ _).trans (Nat.le_self_pow ha.ne' _)⟩

def root (n a : ℕ) (ha : 0 < a) := Nat.find (enough n a ha)

theorem root_spec (n a : ℕ) (ha : 0 < a) :
    0 < root n a ha ∧ n ≤ (root n a ha)^a := Nat.find_spec (enough n a ha)

def vars (s : ℕ) := root (bits s) 3 (by decide)
theorem vars_pos (s : ℕ) : 0 < vars s := (root_spec ..).1
theorem cube (s : ℕ) : bits s ≤ vars s^3 := (root_spec ..).2

def radix (s : ℕ) := root (4*s) (vars s) (vars_pos s)
def degree (s : ℕ) := vars s * radix s

theorem radix_pos (s : ℕ) : 0 < radix s := (root_spec ..).1
theorem space (s : ℕ) : 4*s ≤ radix s^vars s := (root_spec ..).2
theorem degree_pos (s : ℕ) : 0 < degree s := Nat.mul_pos (vars_pos s) (radix_pos s)

theorem cube_upper {s : ℕ} (hs : 0 < s) : vars s^3 ≤ 8*bits s := by
  have hp := vars_pos s
  have hb := bits_lower hs
  by_cases hx : vars s = 1
  · rw [hx,one_pow]; omega
  have hm : (vars s-1)^3 ≤ bits s := le_of_not_gt fun he =>
    Nat.find_min (enough (bits s) 3 (by decide)) (show vars s-1 < vars s by omega)
      ⟨by omega,he.le⟩
  calc
    _ ≤ (2*(vars s-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left 8 hm

theorem radix_upper (s : ℕ) : radix s ≤ 2^(vars s^2) := by
  apply Nat.find_min' (enough (4*s) (vars s) (vars_pos s))
  refine ⟨by positivity,(order_lower s).trans ?_⟩
  rw [order,← pow_mul,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (cube s)

structure Book {s : ℕ} (F : Formula s) (d b : ℕ) where
  label : F.Occ ↪ (Fin d → Fin b)
  positive : 0 < d
  base : 0 < b

def book {s : ℕ} (F : Formula s) : Book F (vars s) (radix s) where
  label := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact F.occ_size.trans ((show 3*s ≤ 4*s by omega).trans (space s))))
  positive := vars_pos s
  base := radix_pos s

end DirectedSteiner.SAT
