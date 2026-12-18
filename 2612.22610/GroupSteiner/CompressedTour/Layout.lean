import GroupSteiner.RecursiveSearch

/-! Section 4 in units of one schedule slot. The reindexing by remaining
height makes a block of height d have exactly q^d slots. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

def params (n : ℕ) : Params :=
  ⟨max 2 (Nat.clog 4 (Nat.clog 2 (32*n))),le_max_left ..⟩

theorem b_four (P : Params) : P.b = 4^P.p := by rw [P.b_pow,pow_mul]; rfl

theorem param_size (n : ℕ) : 32*n ≤ 2^(params n).b := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
  rw [b_four]
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mp (le_max_right ..)

theorem param_min {n : ℕ} {P : Params} (hp : 32*n ≤ 2^P.b) : (params n).p ≤ P.p := by
  have hm := Nat.clog_le_of_le_pow hp
  rw [b_four] at hm
  exact max_le P.hp (Nat.clog_le_of_le_pow hm)

theorem param_log {n : ℕ} (hn : 0 < n) :
    (params n).b ≤ 4*(5 + Nat.clog 2 n) := by
  have hc : Nat.clog 2 (32*n) ≤ 5 + Nat.clog 2 n := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul_left 32 (Nat.le_pow_clog (by decide) n)
  rw [b_four]
  change 4^(max 2 (Nat.clog 4 (Nat.clog 2 (32*n)))) ≤ _
  rcases le_total (Nat.clog 4 (Nat.clog 2 (32*n))) 2 with he|he
  · rw [max_eq_left he]; omega
  · rw [max_eq_right he]
    have hl : 1 < Nat.clog 2 (32*n) := by
      by_contra! h
      have ht := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
      omega
    have hk := Nat.pow_pred_clog_lt_self 4 hl
    have hd := Nat.clog_pos (by decide : 1 < 4) hl
    rw [← Nat.sub_add_cancel hd, pow_succ']
    exact Nat.mul_le_mul_left _ (hk.le.trans hc)

theorem param_poly {n : ℕ} (hn : 0 < n) :
    2^(params n).b ≤ (64*n)^4 := by
  have he : 2^(Nat.clog 2 n) ≤ 2*n := by
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|ht
    · subst n; simp
    have hd := Nat.clog_pos (by decide : 1 < 2) ht
    have hh := Nat.pow_pred_clog_lt_self 2 ht
    rw [← Nat.sub_add_cancel hd,pow_succ']
    exact Nat.mul_le_mul_left _ hh.le
  apply (Nat.pow_le_pow_right (by decide) (param_log hn)).trans
  rw [mul_comm 4,pow_mul,pow_add]
  exact Nat.pow_le_pow_left (by omega) _

structure Layout where
  P : Params
  D : ℕ
  n : ℕ
  positive : 0 < D
  size : 32*n ≤ P.q^D
  depth : D ≤ P.b
  dp : D*P.p ≤ 2*P.b
  bits : 32*n ≤ 2^P.b

namespace Layout
variable (C : Layout)

def make (n : ℕ) (hn : 0 < n) : Layout := by
  let P := params n
  let D := Nat.clog P.q (32*n)
  have hp := P.hp
  have hq : 1 < P.q := lt_of_lt_of_le (by decide) P.q_ge
  have hd : 0 < D := Nat.clog_pos hq (by omega)
  have hs : P.q^(D-1) < 32*n := Nat.pow_pred_clog_lt_self P.q (by omega)
  have hb : 32*n ≤ 2^P.b := param_size n
  have hm : P.p*(D-1) < P.b := by
    apply Nat.lt_of_not_ge
    intro he
    have ht := hb.trans (Nat.pow_le_pow_right (by decide) he)
    rw [pow_mul] at ht
    exact hs.not_ge ht
  have hd' : D ≤ P.b := by
    have := Nat.mul_le_mul_right (D-1) hp
    omega
  have hp' : P.p ≤ P.b := by
    rw [P.b_pow]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans Nat.lt_two_pow_self.le
  refine ⟨P,D,n,hd,Nat.le_pow_clog hq _,hd',?_,hb⟩
  rw [Nat.mul_sub, Nat.mul_one] at hm
  rw [mul_comm]
  omega

def M := C.P.q^C.D
def span (d : ℕ) := C.P.q^d
def R (d : ℕ) : ℝ := C.span d
def unit (d : ℕ) := C.R d / (C.D:ℝ)^2
def rho (d : ℕ) := if d = 0 then 0 else C.R d / C.P.b

theorem q_pos : 0 < (C.P.q:ℝ) := by exact_mod_cast C.P.q_pos
theorem b_pos : 0 < (C.P.b:ℝ) := by exact_mod_cast C.P.b_pos
theorem D_pos : 0 < (C.D:ℝ) := by exact_mod_cast C.positive
theorem M_pos : 0 < C.M := pow_pos C.P.q_pos _
theorem span_pos (d : ℕ) : 0 < C.span d := pow_pos C.P.q_pos _
theorem R_pos (d : ℕ) : 0 < C.R d := by unfold R; exact_mod_cast C.span_pos d
theorem unit_pos (d : ℕ) : 0 < C.unit d := div_pos (C.R_pos d) (pow_pos C.D_pos _)
theorem rho_nonneg (d : ℕ) : 0 ≤ C.rho d := by
  unfold rho
  split
  · exact le_rfl
  · exact (div_pos (C.R_pos _) C.b_pos).le

theorem span_succ (d : ℕ) : C.span (d+1) = C.P.q * C.span d := pow_succ' ..
theorem R_succ (d : ℕ) : C.R (d+1) = C.P.q * C.R d := by
  simp only [R,span_succ,Nat.cast_mul]
theorem unit_succ (d : ℕ) : C.unit (d+1) = C.P.q * C.unit d := by
  rw [unit,unit,R_succ,mul_div_assoc]
theorem R_mono {d e : ℕ} (h : d ≤ e) : C.R d ≤ C.R e := by
  unfold R
  exact_mod_cast (show C.span d ≤ C.span e from Nat.pow_le_pow_right C.P.q_pos h)
theorem rho_bound (d : ℕ) : C.rho d ≤ C.R d / C.P.b := by
  unfold rho
  split
  · exact (div_pos (C.R_pos d) C.b_pos).le
  · exact le_rfl
theorem rho_le (d : ℕ) : C.rho d ≤ C.R d :=
  (C.rho_bound d).trans (div_le_self (C.R_pos d).le (by exact_mod_cast C.P.b_pos))

theorem M_poly {n : ℕ} (hn : 0 < n) : (make n hn).M ≤ (64*n)^8 := by
  let c := make n hn
  have hs : c.M ≤ 2^(2*c.P.b) := by
    unfold M Search.Params.q
    rw [← pow_mul,mul_comm c.P.p]
    exact Nat.pow_le_pow_right (by decide) c.dp
  apply hs.trans
  rw [mul_comm 2,pow_mul,show 8=4*2 by rfl,pow_mul]
  exact Nat.pow_le_pow_left (param_poly hn) _

end Layout
end GroupSteiner.Tour
