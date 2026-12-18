import DirectedSteiner.Lower.StageSpaces

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem step_decay (k j : ℕ) (h : cutoff n < (smaller n)^[j] k) :
    (smaller n)^[j] k * (256+j) ≤ 256*k := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    let a := (smaller n)^[j] k
    change cutoff n < smaller n a at h
    change smaller n a * (256+(j+1)) ≤ 256*k
    have hs : smaller n a * 256 ≤ 255*a := by
      unfold smaller at h ⊢
      omega
    have hl : smaller n a ≤ a := by omega
    have hh : a * (256+j) ≤ 256*k := ih (h.trans_le hl)
    rw [mul_add] at hh
    rw [mul_add,mul_add]
    have hm := Nat.mul_le_mul_right j hl
    omega

private theorem block_decay (k t : ℕ) (h : cutoff n < (smaller n)^[256*t] k) :
    (smaller n)^[256*t] k * 2^t ≤ k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply] at h ⊢
    have hs := step_decay _ _ h
    have hh : (smaller n)^[256] ((smaller n)^[256*t] k) * 2 ≤
        (smaller n)^[256*t] k := by omega
    rw [pow_succ',← mul_assoc]
    apply (Nat.mul_le_mul_right _ hh).trans
    exact ih (by omega)

theorem large_admissible {s : ℕ} (hn : 8 ≤ n) (hs : cutoff n < s) (hsn : s ≤ n) :
    admissible n (s/2) := by
  unfold cutoff at hs
  refine ⟨by omega,?_⟩
  have hb : 4*n+1 < 2^(Nat.clog 2 n + 4) := by
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  apply (Nat.pow_lt_pow_left hb (by decide : 4 ≠ 0)).trans_le
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem final_degree (n : ℕ) : (smaller n)^[rounds n] n ≤ cutoff n := by
  unfold rounds
  by_contra! h
  have hb := block_decay _ _ h
  have hp : 0 < (smaller n)^[256*(Nat.clog 2 n+1)] n := (Nat.zero_le _).trans_lt h
  have hl := (Nat.le_mul_of_pos_left _ hp).trans hb
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (Nat.clog 2 n))).not_ge
    (hl.trans (Nat.le_pow_clog (by decide) n))

end DirectedSteiner.Fixed.Odd.Construction
