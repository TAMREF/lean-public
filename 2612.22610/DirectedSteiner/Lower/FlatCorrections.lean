import DirectedSteiner.Lower.FlatSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable (K : Type) [Field K]

private theorem end_terms (i : ℕ) (P Q : K[X]) :
    X^i ∣ X^i * P + X^(i+1) * Q ∧
    (X^i * P + X^(i+1) * Q).coeff i = P.eval 0 := by
  constructor
  · exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (Nat.le_succ i)) _)
  · rw [coeff_add,coeff_X_pow_mul',coeff_X_pow_mul']
    simp [coeff_zero_eq_eval_zero]

private theorem end_degree (i j : ℕ) (P : K[X]) (hP : P.natDegree ≤ 1) (a : K) :
    (X^i * (P^j * C a)).natDegree ≤ i + j := by
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  apply Nat.add_le_add_left
  exact (natDegree_mul_C_le _ _).trans (natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ hP).trans_eq (Nat.mul_one _)))

private theorem correction_at (i : ℕ) (v : Bool → K) :
    ∃ R : K[X], R.natDegree ≤ 2*i+1 ∧ ∀ c : Bool,
      X^i ∣ R.comp (C (bitVal c) + X) ∧
      (R.comp (C (bitVal c) + X)).coeff i = v c := by
  let R : K[X] := X^i * ((1-X)^(i+1) * C (v false)) +
    X^(i+1) * ((X-1)^i * C (v true))
  have h₀ : (1-X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h₁ : (X-1 : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  refine ⟨R,(natDegree_add_le _ _).trans (max_le
    ((end_degree K i (i+1) _ h₀ _).trans (by omega))
    ((end_degree K (i+1) i _ h₁ _).trans (by omega))),?_⟩
  intro c
  cases c with
  | false =>
    simp only [bitVal,Bool.false_eq_true,ite_false,map_zero,zero_add,comp_X]
    obtain ⟨hd,hc⟩ := end_terms K i ((1-X)^(i+1) * C (v false)) ((X-1)^i * C (v true))
    exact ⟨hd,hc.trans (by simp)⟩
  | true =>
    have he : R.comp (1+X) = X^i * ((1+X)^(i+1) * C (v true)) +
        X^(i+1) * ((1+X)^i * ((-1)^(i+1) * C (v false))) := by
      simp only [R,add_comp,mul_comp,pow_comp,X_comp,sub_comp,one_comp,C_comp]
      rw [show (1 : K[X]) - (1+X) = (-1)*X by ring,
        show (1 : K[X]) + X - 1 = X by ring,mul_pow]
      ring
    simp only [bitVal,ite_true,map_one,he]
    obtain ⟨hd,hc⟩ := end_terms K i ((1+X)^(i+1) * C (v true))
      ((1+X)^i * ((-1)^(i+1) * C (v false)))
    exact ⟨hd,hc.trans (by simp)⟩

theorem flat_corrections : ∃ q : ℕ → K[X], Corrections q := by
  choose R hdeg hjet using correction_at K
  let shift := fun c : Bool => C (bitVal c : K) + X
  let terms := fun (i : ℕ) (f : Bool → K[X]) => R i (fun c => -(f c).coeff i)
  let rem : ℕ → Bool → K[X] := Nat.rec (motive := fun _ => Bool → K[X])
    (fun c => -C (bitVal c))
    (fun i f c => f c + (terms i f).comp (shift c))
  let q := fun i => terms i (rem i)
  have step (i : ℕ) (c : Bool) : rem (i+1) c = rem i c + (q i).comp (shift c) := rfl
  have hd (i : ℕ) (c : Bool) : X^i ∣ (q i).comp (shift c) :=
    (hjet i (fun t => -(rem i t).coeff i) c).1
  have hc (i : ℕ) (c : Bool) : ((q i).comp (shift c)).coeff i = -(rem i c).coeff i :=
    (hjet i (fun t => -(rem i t).coeff i) c).2
  have vanish (i : ℕ) (c : Bool) : X^i ∣ rem i c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step,X_pow_dvd_iff]
      intro j hj
      rw [coeff_add]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · rw [X_pow_dvd_iff.mp ih j h,X_pow_dvd_iff.mp (hd i c) j h,add_zero]
      · rw [hc,add_neg_cancel]
  have partial_sum (i : ℕ) (c : Bool) :
      (∑ j ∈ range i, (q j).comp (shift c)) - C (bitVal c) = rem i c := by
    induction i with
    | zero => rw [range_zero,sum_empty,zero_sub]; rfl
    | succ i ih => rw [sum_range_succ,step,← ih]; ring
  refine ⟨q,fun i => hdeg i _,hd,fun i c => ?_⟩
  exact (partial_sum (i+1) c).symm ▸ vanish (i+1) c

end DirectedSteiner.Fixed.Odd.Construction
