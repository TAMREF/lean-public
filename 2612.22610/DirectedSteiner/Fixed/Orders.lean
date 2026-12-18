import DirectedSteiner.Fixed.Transfer
import DirectedSteiner.SAT.Asymptotic

/-! A fixed number of variables suffices at fixed polynomial loss exponent.
The two field orders are chosen independently. -/

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Fixed.Transfer

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem rounded_root {p k : ℕ} (hp : 1 < p) (hk : 0 < k) :
    ∃ b : ℕ, 1 < b ∧ b ≤ p ∧ p ≤ b^k ∧ b^k ≤ 2^k*p := by
  have hex : ∃ b : ℕ, p ≤ b^k := ⟨p,Nat.le_self_pow hk.ne' _⟩
  let b := Nat.find hex
  have hl : p ≤ b^k := Nat.find_spec hex
  have hb : 1 < b := by
    by_contra! hn
    exact hp.not_ge (hl.trans ((Nat.pow_le_pow_left hn _).trans_eq (one_pow _)))
  have ht : (b-1)^k < p := lt_of_not_ge (Nat.find_min hex (show b-1 < b by omega))
  refine ⟨b,hb,Nat.find_min' hex (Nat.le_self_pow hk.ne' _),hl,?_⟩
  calc
    _ ≤ (2*(b-1))^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^k*p := by rw [mul_pow]; exact Nat.mul_le_mul_left _ ht.le

private theorem order_cost {p d b k : ℕ} {ε : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hk : 0 < k) (he : 8 < (k:ℝ)*ε) (hroot : b^k ≤ 2^k*p)
    (hbig : ((32*(d+1))^3)^k * (2^k)^3 ≤ p) :
    (((32*(d*b+1))^3:ℕ):ℝ) ≤ (p:ℝ)^(ε/2) := by
  have h : ((32*(d*b+1))^3)^k ≤ p^4 := by
    calc
      _ ≤ ((32*(d+1)*b)^3)^k := Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (by rw [mul_assoc,add_mul,one_mul]; omega) _) _
      _ = ((32*(d+1))^3)^k * (b^k)^3 := by
        rw [mul_pow,mul_pow,← pow_mul b,← pow_mul b,Nat.mul_comm k]
      _ ≤ ((32*(d+1))^3)^k * (2^k*p)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot _)
      _ ≤ p^4 := by
        rw [mul_pow (2^k),← mul_assoc,pow_succ' p 3]
        exact Nat.mul_le_mul_right _ hbig
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  calc
    _ ≤ (p:ℝ)^4 := by exact_mod_cast h
    _ ≤ ((p:ℝ)^(ε/2))^k := by
      rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast _ 4]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.le)
      push_cast
      linarith

theorem orders {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ p : ℕ in atTop,
      ∃ b q s : ℕ, p^4 ≤ b^d ∧
        q.Prime ∧ 4*p*p^40 < q ∧ q ≤ p^44 ∧ 8*(d*b+1) ≤ q-1 ∧
        ((68*(d*b+1)^2:ℕ):ℝ) ≤ (p:ℝ)^(ε/2) ∧
        0 < s ∧ 16*(d*b+1) ≤ 2^s ∧ 2^s ≤ p^44 ∧
        (((2^s)^3:ℕ):ℝ) ≤ (p:ℝ)^(ε/2) := by
  obtain ⟨k,hkε⟩ := exists_nat_gt (8/ε)
  have hk : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hkε)
  let d := 4*k
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (32*(d+1)),
    eventually_ge_atTop (((32*(d+1))^3)^k * (2^k)^3)] with p hp hbig
  have hp₈ : 8 ≤ p := by omega
  have hp₀ : 0 < p := by omega
  obtain ⟨b,hb,hbp,hroot,hroot'⟩ := rounded_root (by omega : 1 < p) hk
  obtain ⟨q,hprime,hql,hqu⟩ := Integer.prime hp₀ (pow_pos hp₀ 40)
  let s := Nat.clog 2 (16*(d*b+1))
  have hs : 0 < s := Nat.clog_pos (by decide) (by omega)
  have hu : 2^s ≤ 32*(d*b+1) := by
    have h : 2^(s-1) < 16*(d*b+1) :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 16*(d*b+1))
    calc
      _ = 2^(s-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hs]
      _ ≤ _ := by omega
  have hfit : 32*(d*b+1) ≤ p^2 := by
    calc
      _ ≤ 32*(d+1)*b := by rw [mul_assoc 32 (d+1) b,add_mul,one_mul]; omega
      _ ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul hp hbp
  have hcost := order_cost (by omega : 1 < p) hb hk ((div_lt_iff₀ he).mp hkε) hroot' hbig
  refine ⟨b,q,s,?_,hprime,hql,?_,?_,?_,hs,Nat.le_pow_clog (by decide) _,
    hu.trans (hfit.trans (Nat.pow_le_pow_right hp₀ (by decide))),?_⟩
  · unfold d
    rw [Nat.mul_comm 4 k,pow_mul]
    exact Nat.pow_le_pow_left hroot _
  · apply hqu.trans
    calc
      _ ≤ p^3*p*p^40 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (hp₈.trans (Nat.le_self_pow (by decide) _)))
      _ = p^44 := by ring
  · have h : p^2 ≤ 4*p*p^40 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) _)
    omega
  · apply le_trans _ hcost
    apply Nat.cast_le.mpr
    rw [mul_pow,pow_succ' (d*b+1) 2,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact (Nat.cast_le.mpr (Nat.pow_le_pow_left hu 3)).trans hcost

end DirectedSteiner.Fixed.Transfer
