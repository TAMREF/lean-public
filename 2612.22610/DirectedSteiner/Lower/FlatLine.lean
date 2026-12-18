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

variable {K : Type} [Field K]

private theorem scaled_power {P : K[X]} {k : ℕ} (h : X^k ∣ P) (z : K) :
    X^k ∣ P.comp (X * C z) := by
  obtain ⟨Q,hQ⟩ := h
  rw [hQ,mul_comp,pow_comp,X_comp]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _) _

private theorem linear_degree (a z : K) : (C a + X * C z).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  refine max_le (by simp) (natDegree_mul_le.trans ?_)
  simp

private theorem sum_correction {q : ℕ → K[X]} (h : Corrections q)
    (c : Bool) (z : K) (P : ℕ → K[X]) (u : K)
    (hp : ∀ j, X^(j+1) ∣ P j - C u) :
    X^(d+1) ∣ (∑ j ∈ range (d+1),
      (q j).comp (C (bitVal c) + X * C z) * P (d-j)) - C (bitVal c * u) := by
  let Q (j : ℕ) := (q j).comp (C (bitVal c) + X * C z)
  have hs : X^(d+1) ∣ (∑ j ∈ range (d+1), Q j) - C (bitVal c) := by
    simpa only [sub_comp,C_comp,Polynomial.sum_comp,comp_assoc,add_comp,X_comp,Q]
      using scaled_power (h.2.2 d c) z
  have ht : X^(d+1) ∣ ∑ j ∈ range (d+1), Q j * (P (d-j) - C u) := by
    apply dvd_sum
    intro j hj
    have hq : X^j ∣ Q j := by
      simpa only [comp_assoc,add_comp,C_comp,X_comp,Q] using scaled_power (h.2.1 j c) z
    have he := mul_dvd_mul hq (hp (d-j))
    rw [← pow_add,show j+(d-j+1) = d+1 by have := mem_range.mp hj; omega] at he
    exact he
  have he := dvd_add ht (dvd_mul_of_dvd_left hs (C u))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_mul,sub_add_sub_cancel] at he
  rw [map_mul]
  exact he

theorem flat_line {q : ℕ → K[X]} (h : Corrections q) (m d : ℕ) (c : Fin m → Bool) (y : Fin m → K) :
    let P := along q m d c y
    P.natDegree ≤ m + 2*d ∧
    X^(d+1) ∣ P - C (∏ i, bitVal (K:=K) (c i)) ∧
    ∀ t : K, P.eval t = flat q m d (fun i => bitVal (c i) + t*y i) := by
  induction m generalizing d with
  | zero => simp [flat,along]
  | succ m ih =>
    let c' : Fin m → Bool := fun i => c i.succ
    let y' : Fin m → K := fun i => y i.succ
    refine ⟨?_,?_,?_⟩
    · rw [along]
      apply natDegree_sum_le_of_forall_le
      intro j hj
      apply natDegree_mul_le.trans
      have hq := (natDegree_comp_le (p:=q j)
        (q:=C (bitVal (c 0)) + X * C (y 0))).trans
        (Nat.mul_le_mul (h.1 j) (linear_degree _ _))
      apply (Nat.add_le_add hq (ih (d-j) c' y').1).trans
      have := mem_range.mp hj
      omega
    · rw [along,Fin.prod_univ_succ]
      exact sum_correction h (c 0) (y 0) (fun j => along q m j c' y')
        (∏ i, bitVal (c' i)) (fun j => (ih j c' y').2.1)
    · intro t
      rw [along,flat,eval_finsetSum]
      refine sum_congr rfl fun j _ => ?_
      rw [eval_mul,eval_comp,eval_add,eval_C,eval_mul,eval_X,eval_C]
      exact congrArg (_ * ·) ((ih (d-j) c' y').2.2 t)

end DirectedSteiner.Fixed.Odd.Construction
