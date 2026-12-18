import GroupSteiner.EntropyExchange

/-! The parameters of Sections 3, 5 and 6. Exact arithmetic is used up to
the logarithmic alphabet bound. -/

noncomputable section
open Finset
namespace GroupSteiner.Search

def A : ℕ := 2^16

structure Params where
  p : ℕ
  hp : 2 ≤ p

namespace Params
variable (P : Params)

def q := 2^P.p
def b := P.q^2
def S := 1024 * P.b
def r := P.q + 2
def L := 2 * A * P.S
def Q := P.L^2
def T := 4 * P.Q
def letters (h : ℕ) := (2*2^(32*h)+1) * (P.T+1)^3

theorem q_ge : 4 ≤ P.q := Nat.pow_le_pow_right (by decide : 0 < 2) P.hp
theorem q_pos : 0 < P.q := lt_of_lt_of_le (by decide) P.q_ge
theorem b_pos : 0 < P.b := pow_pos P.q_pos _
theorem S_pos : 0 < P.S := Nat.mul_pos (by decide) P.b_pos
theorem L_pos : 0 < P.L := Nat.mul_pos (by decide) P.S_pos
theorem Q_pos : 0 < P.Q := pow_pos P.L_pos _
theorem T_pos : 0 < P.T := Nat.mul_pos (by decide) P.Q_pos

theorem b_pow : P.b = 2^(2*P.p) := by rw [b,q,mul_comm 2 P.p,pow_mul]
theorem L_pow : P.L = 2^(27+2*P.p) := by
  rw [L,S,P.b_pow,pow_add]
  unfold A
  ring

theorem b_le_L : P.b ≤ P.L := by
  have := P.b_pos
  unfold L S A
  omega

theorem r_le_b : P.r ≤ P.b := by
  have h := P.q_ge
  unfold r b
  nlinarith

theorem r_le_L : P.r ≤ P.L := P.r_le_b.trans P.b_le_L
theorem two_r_le_Q : 2 * P.r ≤ P.Q := by
  have hs := P.r_le_L
  have hr : 2 ≤ P.r := by unfold r; omega
  unfold Q
  nlinarith

theorem L_le_Q : P.L ≤ P.Q := by
  have h := P.L_pos
  unfold Q
  nlinarith

theorem four_le_Ah {h : ℕ} (hh : P.p ≤ h) : 4 < A*h := by
  have := P.hp
  unfold A
  omega

theorem dp_margin {h : ℕ} (hh : P.q ≤ h) : P.r ≤ A*h := by
  have := P.q_ge
  unfold A r
  omega

theorem log_L {h : ℕ} (hh : P.p ≤ h) :
    lg P.L = 27+2*(P.p:ℝ) ∧ lg P.L ≤ 16*h := by
  rw [P.L_pow, Nat.cast_pow,Nat.cast_ofNat,lg_pow_two]
  have ht := P.hp
  constructor
  · push_cast; rfl
  · exact_mod_cast (by omega : 27+2*P.p ≤ 16*h)

theorem T_bound {h : ℕ} (hh : P.p ≤ h) : P.T + 1 ≤ 2^(34*h) := by
  have ht := P.hp
  have hq := P.Q_pos
  calc
    P.T + 1 ≤ 8 * P.Q := by unfold T; omega
    _ = 2^(3+(27+2*P.p)*2) := by
      rw [Q,P.L_pow,pow_add _ 3, pow_mul _ (27+2*P.p) 2]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem letters_bound {h : ℕ} (hh : P.p ≤ h) : P.letters h ≤ 2^(140*h) := by
  have ht := P.hp
  have h1 : 2*2^(32*h)+1 ≤ 2^(2+32*h) := by
    have hp : 0 < 2^(32*h) := by positivity
    rw [pow_add]
    omega
  calc
    P.letters h ≤ 2^(2+32*h) * (2^(34*h))^3 :=
      Nat.mul_le_mul h1 (Nat.pow_le_pow_left (P.T_bound hh) 3)
    _ = 2^(2+32*h+(34*h)*3) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem log_T {h : ℕ} (hh : P.p ≤ h) : lg (P.T+1:ℕ) ≤ 34*h := by
  have hn := lg_mono (a:=((P.T+1:ℕ):ℝ)) (b:=(2:ℝ)^(34*h)) (by positivity)
    (by exact_mod_cast P.T_bound hh)
  rw [lg_pow_two] at hn
  simpa using hn

theorem letters_pos (h : ℕ) : 0 < P.letters h := by unfold letters; positivity

theorem log_letters {h : ℕ} (hh : P.p ≤ h) : lg (P.letters h) ≤ 140*h := by
  have hn := lg_mono (a:=(P.letters h:ℝ)) (b:=(2:ℝ)^(140*h))
    (by exact_mod_cast P.letters_pos h) (by exact_mod_cast P.letters_bound hh)
  rw [lg_pow_two] at hn
  simpa using hn

theorem K_bound {h : ℕ} (hh : P.p ≤ h) : entropyCap (P.letters h) P.T ≤ 500*h := by
  have ht : (2:ℝ) ≤ h := by exact_mod_cast P.hp.trans hh
  have hm := lg_mono (a:=(P.T:ℝ)) (b:=((P.T+1:ℕ):ℝ))
    (by exact_mod_cast P.T_pos) (by norm_num)
  unfold entropyCap
  linarith [P.log_letters hh,P.log_T hh]

theorem charge_bound {h : ℕ} (hh : P.p ≤ h) :
    (P.T:ℝ) / P.Q * (2 + 2 * entropyCap (P.letters h) P.T + lg (P.letters h)) ≤
      A * (h:ℝ) / 4 := by
  have ht : (2:ℝ) ≤ h := by exact_mod_cast P.hp.trans hh
  have he : (P.T:ℝ) / P.Q = 4 := by
    have hq : 0 < (P.Q:ℝ) := by exact_mod_cast P.Q_pos
    rw [div_eq_iff hq.ne',T,Nat.cast_mul,Nat.cast_ofNat]
  rw [he]
  unfold A
  push_cast
  linarith [P.log_letters hh,P.K_bound hh]

end Params

def childParam (x h ell : ℕ) := x + A*h - ell

theorem childParam_le (x h ell : ℕ) : childParam x h ell ≤ x + A*h := Nat.sub_le _ _

theorem childParam_eq (x h ell : ℕ) :
    childParam x h ell = max 0 (x+A*h-ell) := by simp [childParam]

theorem childParam_pos {x h ell : ℕ} (hp : 0 < childParam x h ell) :
    childParam x h ell + ell = x + A*h := by unfold childParam at *; omega

end GroupSteiner.Search
