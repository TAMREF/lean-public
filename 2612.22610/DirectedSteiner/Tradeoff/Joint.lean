import DirectedSteiner.Tradeoff.Batch

/-! Theorem 11.1. Total time includes every timeout, construction and
verification scan, including those after the successful scale. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT
namespace Saving

variable {P : Saving} {s l : ℕ}

variable {B : Bounds} (A : Algorithm B)

theorem trial_cost {v t z : ℕ} (hz : 0 < z) (hv : lg v ≤ 1207*(z:ℝ))
    (ht : lg t ≤ 1207*(z:ℝ)) :
    t + v^6 + 2^z ≤ 2^(7244*z) := by
  have hx : v ≤ 2^(1207*z) := by
    have he := Program.power_bound hv
    rw [show 1207*(z:ℝ) = (↑(1207*z:ℕ):ℝ) by push_cast; ring,two_nat] at he
    exact_mod_cast he
  have hy : t ≤ 2^(1207*z) := by
    have he := Program.power_bound ht
    rw [show 1207*(z:ℝ) = (↑(1207*z:ℕ):ℝ) by push_cast; ring,two_nat] at he
    exact_mod_cast he
  have ha : t+v^6 ≤ 2^(7242*z+1) := by
    apply Clique.sum_power (by decide)
    · exact hy.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (Nat.pow_le_pow_left hx 6).trans_eq
        (by rw [← pow_mul]; congr 1; omega)
  exact (Clique.sum_power (by decide) ha
    (Nat.pow_le_pow_right (by decide) (by omega : z ≤ 7242*z+1))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem cut_pos (P : Saving) (hs : 0 < s) : 0 < P.cut s := by
  have ha := slack_pos hs
  exact Nat.ceil_pos.mpr (by positivity)

theorem batch_cost (P : Saving) (F : Formula s) (hs : 0 < s ∧ P.cut s ≤ s)
    (w : (P.batch A F hs).Tape) : (P.batch A F hs).steps w ≤ 2^(7245*P.cut s) := by
  let R (i : P.levels s) := (P.select hs i).trial.perform F A (some (2^P.cut s))
  have he (i : P.levels s) (v : (R i).Tape) : (R i).steps v ≤ 2^(7244*P.cut s) := by
    let W := P.select hs i
    obtain ⟨_,_,_,_,hv,ht⟩ := W.trial.sizes F
    exact (W.trial.limited F A (r:=2^P.cut s) v).trans
      (trial_cost (P.cut_pos hs.1) (hv.trans W.limit) (ht.trans W.limit))
  apply (Decision.combine_cost (R:=R) he w).trans
  have hn : Fintype.card ↥(P.levels s) ≤ 2^P.cut s := by
    rw [Fintype.card_coe]
    exact (P.trials s).trans ((Nat.succ_le_succ (Nat.log_le_self 2 _)).trans Nat.lt_two_pow_self)
  apply (Nat.mul_le_mul_right _ hn).trans_eq
  rw [← pow_add]; congr 1; omega

theorem solve_bound (P : Saving) : Program.Within (P.solve A) P.power := by
  intro δ hδ
  have hl := absorbed (C:=14490) (r:=(4:ℕ)) (by positivity)
    (show P.power < P.power+δ by linarith)
  filter_upwards [hl,P.cut_small,eventually_gt_atTop (0:ℕ)] with s hx he hs
  intro F
  have hw := And.intro hs he
  rw [solve,dite_eq_left hw]
  intro w
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (batch_cost A P F hw w)
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat] at hb
  apply hb.trans
  apply two_mono.monotone
  rw [Real.rpow_natCast] at hx
  push_cast
  linarith only [hx,P.cut_upper hs]

theorem joint (P : Saving) (hp : B.Product P.θ P.ε) :
    ∃ n, Program.Correct (Program.initial (P.solve A) n) ∧
      Program.Within (Program.initial (P.solve A) n) (1-P.ε/(1+P.θ)) ∧
      (A.Deterministic → Program.Deterministic (Program.initial (P.solve A) n)) := by
  rw [← P.formula]
  apply Program.pad _ _ (solve_bound A P) (fixed_tapes A P)
  filter_upwards [ready hp] with s hs
  obtain ⟨C,hc⟩ := hs
  exact correct A hc

end Saving
end DirectedSteiner.Tradeoff
