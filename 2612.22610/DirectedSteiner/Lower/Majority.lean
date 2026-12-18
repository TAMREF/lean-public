import DirectedSteiner.Tradeoff.Tapes
import Mathlib.Data.Nat.Log

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def repeats (s : ℕ) := 12 * Nat.clog 2 (12*s)

def fail (m : ℕ) (good : Ω → Prop) (w : Fin m → Ω) :=
  2*(univ.filter (fun j => ¬ good (w j))).card ≥ m

theorem amplify (good : Ω → Prop) (h : Tradeoff.Often good) {s : ℕ} (hs : 0 < s) :
    12*s*(univ.filter (fail (repeats s) good)).card ≤
      Fintype.card (Fin (repeats s) → Ω) := by
  let l := Nat.clog 2 (12*s)
  let m := 12*l
  let wt (ω : Ω) : ℕ := if ¬good ω then 2 else 1
  let W (w : Fin m → Ω) := ∏ j, wt (w j)
  let S := univ.filter (fail m good)
  have hw : 3 * ∑ ω, wt ω ≤ 4 * Fintype.card Ω := by
    have he (ω : Ω) : wt ω = 1 + if ¬good ω then 1 else 0 := by
      unfold wt
      split <;> rfl
    have hcnt := card_filter_add_card_filter_not (s:=univ) good
    rw [card_univ] at hcnt
    simp only [he,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,sum_boole,Nat.cast_id]
    unfold Tradeoff.Often at h
    omega
  have hw' : ∑ w, W w = (∑ ω, wt ω)^m := by
    unfold W
    rw [← Fintype.prod_sum (fun _ : Fin m => wt),prod_const,card_univ,Fintype.card_fin]
  have hb : S.card * 2^(6*l) ≤ (∑ ω, wt ω)^m := by
    calc
      _ = ∑ _ ∈ S, (2:ℕ)^(6*l) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ w ∈ S, W w := by
        apply sum_le_sum
        intro w hw
        have he := (mem_filter.mp hw).2
        unfold fail at he
        have hh : 6*l ≤ (univ.filter (fun j => ¬good (w j))).card := by
          change 12*l ≤ 2*(univ.filter (fun j => ¬good (w j))).card at he
          omega
        unfold W wt
        rw [← prod_filter,prod_const]
        exact Nat.pow_le_pow_right (by decide) hh
      _ ≤ ∑ w, W w := sum_le_sum_of_subset (subset_univ _)
      _ = _ := hw'
  have hl : 0 < l := Nat.clog_pos (by decide) (by omega)
  have hbase : 2^l * 4^m < 3^m * 2^(6*l) := by
    unfold m
    rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hl.ne'
  rw [Fintype.card_fun,Fintype.card_fin]
  change 12*s*S.card ≤ Fintype.card Ω ^ m
  apply Nat.le_of_mul_le_mul_right (c:=3^m * 2^(6*l)) _ (by positivity)
  calc
    _ = 12*s * (3^m * (S.card * 2^(6*l))) := by ac_rfl
    _ ≤ 2^l * (3^m * (∑ ω, wt ω)^m) :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.mul_le_mul_left _ hb)
    _ ≤ 2^l * (4 * Fintype.card Ω)^m := by
      rw [← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = (2^l * 4^m) * Fintype.card Ω^m := by rw [mul_pow,mul_assoc]
    _ ≤ (3^m * 2^(6*l)) * Fintype.card Ω^m :=
      (Nat.mul_lt_mul_of_pos_right hbase (pow_pos Fintype.card_pos _)).le
    _ = _ := mul_comm _ _

end DirectedSteiner.SAT.Decide
