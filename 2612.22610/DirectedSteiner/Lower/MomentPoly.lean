import DirectedSteiner.Lower.MomentLaw

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem cast_unit [Fact p.Prime] {k : ℕ} (hl : 0 < k) (hu : k < p) :
    IsUnit (k : ZMod p) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply Nat.Coprime.symm
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    (Nat.not_dvd_of_pos_of_lt hl hu)

private theorem recurrence_degree [Fact p.Prime] {k : ℕ} {P Q : Polynomial (ZMod p)}
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k-1) (M c z : ZMod p) :
    (((C M - X)*P - C c*Q) * C z).natDegree ≤ k+1 := by
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have hh := natDegree_sub_le (C M) X
    rw [natDegree_C,natDegree_X] at hh
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_C]
    omega

theorem moment_poly [Fact p.Prime] (hb : b < p) (hm : 0 < m) (hmp : m < p)
    (w : Key b m) {k : ℕ} (hk : k ≤ d) (hd : d ≤ b) :
    ∃ P : Polynomial (ZMod p), P.natDegree ≤ k ∧
      ∀ (r : ZMod m) (a : Joint b p), Fiber w d r a →
        ∀ S T : Finset (Fin b), S.card + k ≤ d → T.card = k →
          moment a S T = P.eval (level w r) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨1,by simp,?_⟩
      intro r a ha S T hS hT
      have he := card_eq_zero.mp hT
      subst T
      simpa [moment,parity] using ha.2.2 S (by omega)
    | succ k =>
      obtain ⟨P,hP,hprev⟩ := ih k (by omega) (by omega)
      obtain ⟨Q,hQ,hlow⟩ := ih (k-1) (by omega) (by omega)
      let M := ∑ i : Fin b, ((w.2 i).val : ZMod p)
      let z := (m:ZMod p) * ((b:ZMod p) - (k:ZMod p))
      have hu : IsUnit z := by
        have hb' := cast_unit (p:=p) (show 0 < b-k by omega) (by omega)
        rw [Nat.cast_sub (by omega)] at hb'
        exact (cast_unit hm hmp).mul hb'
      refine ⟨((C M - X)*P - C ((m:ZMod p)*(k:ZMod p))*Q) * C z⁻¹,
        recurrence_degree hP hQ _ _ _,?_⟩
      intro r a ha S T hS hT
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card by omega)
      let U := T.erase j
      have hc : U.card = k := by rw [show U = T.erase j from rfl,card_erase_of_mem hj,hT]; omega
      have hsum : (∑ i : Fin b, ((w.2 i).val : ZMod p) * moment a (toggle S i) U) =
          M * P.eval (level w r) := by
        unfold M
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        have ht : (toggle S i).card ≤ S.card + 1 := by
          unfold toggle
          split
          · exact card_erase_le.trans (Nat.le_succ _)
          · exact card_insert_le _ _
        rw [hprev r a ha _ U (by omega) hc]
      have hsub : (∑ i ∈ U, moment a S (U.erase i)) =
          (k : ZMod p) * Q.eval (level w r) := by
        calc
          _ = ∑ _i ∈ U, Q.eval (level w r) := by
            apply sum_congr rfl
            intro i hi
            exact hlow r a ha S _ (by omega) (by rw [card_erase_of_mem hi,hc])
          _ = _ := by rw [sum_const,nsmul_eq_mul,hc]
      have he := fiber_identity ha S U j (notMem_erase _ _)
      rw [hprev r a ha S U (by omega) hc,hsum,hsub,show insert j U = T from insert_erase hj,hc] at he
      have hrec : (M - level w r) * P.eval (level w r) -
          (m:ZMod p)*(k:ZMod p) * Q.eval (level w r) = z * moment a S T := by
        rw [sub_mul,he]
        unfold z
        ring
      simp only [eval_mul,eval_sub,eval_C,eval_X]
      rw [hrec,mul_right_comm,ZMod.mul_inv_of_unit z hu,one_mul]

end DirectedSteiner.Fixed.Odd.Construction
