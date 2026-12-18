import DirectedSteiner.Lower.SignSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {I K : Type} [Field K]

def flipPerm (v : I → Bool) : Equiv.Perm (I → Bool) where
  toFun := fun u => flips u v
  invFun := fun u => flips u v
  left_inv u := by funext i; simp [flips]
  right_inv u := by funext i; simp [flips]

def walsh [Fintype I] (f : (I → Bool) → K) (S : Finset I) :=
  (2 ^ Fintype.card I : K)⁻¹ * ∑ u, chi S u * f u

theorem sg_flips (u v : Bool) : sg (K:=K) (xor u v) = sg u * sg v := by
  cases u <;> cases v <;> simp [sg]

theorem chi_flips (u v : I → Bool) (S : Finset I) :
    chi (K:=K) S (flips u v) = chi S u * chi S v := by
  simp only [chi,flips,sg_flips,prod_mul_distrib]

theorem chi_sq (u : I → Bool) (S : Finset I) : chi (K:=K) S u * chi S u = 1 := by
  rw [← chi_flips]
  simp [flips,chi,sg]

theorem chi_top [Fintype I] (u : I → Bool) (S : Finset I) :
    chi (K:=K) S u * chi univ u = chi Sᶜ u := by
  have he : chi (K:=K) univ u = chi S u * chi Sᶜ u := (prod_mul_prod_compl S _).symm
  rw [he,← mul_assoc,chi_sq,one_mul]

theorem chi_sum [Fintype I] (h2 : (2:K) ≠ 0) (S : Finset I) :
    ∑ u, chi (K:=K) S u = if S = ∅ then 2 ^ Fintype.card I else 0 := by
  by_cases hs : S = ∅
  · subst S
    simp [chi]
  rw [ite_eq_right hs]
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hs
  let v (j : I) := decide (j = i)
  have hv : chi (K:=K) S v = -1 := by
    rw [chi,prod_eq_single_of_mem i hi]
    · simp [sg,v]
    · intro j _ hj
      simp [sg,v,hj]
  have he := Equiv.sum_comp (flipPerm v) (chi (K:=K) S)
  change (∑ u, chi (K:=K) S (flips u v)) = _ at he
  simp only [chi_flips,hv,mul_neg_one,sum_neg_distrib] at he
  apply (mul_eq_zero.mp (show (2:K) * (∑ u, chi S u) = 0 from ?_)).resolve_left h2
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp he.symm

theorem walsh_inversion [Fintype I] (h2 : (2:K) ≠ 0) (f : (I → Bool) → K) (u : I → Bool) :
    ∑ T, chi T u * walsh f T = f u := by
  have dual (v : I → Bool) :
      ∑ T, chi (K:=K) T u * chi T v = if u = v then 2 ^ Fintype.card I else 0 := by
    by_cases h : u = v
    · subst v
      simp [chi_sq]
    rw [ite_eq_right h]
    simp only [chi,← prod_mul_distrib]
    rw [← powerset_univ,← prod_one_add]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hu : u i <;> cases hv : v i <;> simp [sg,hu,hv] at hi ⊢
  let a := (2 ^ Fintype.card I : K)⁻¹
  calc
    _ = a * ∑ T, ∑ v, chi T u * chi T v * f v := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T _
      rw [walsh,mul_left_comm]
      simp only [a,mul_sum,mul_assoc]
    _ = a * ∑ v, (∑ T, chi T u * chi T v) * f v := by
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      simp only [dual,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,a]
      rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ h2),one_mul]

end DirectedSteiner.Fixed.Odd.Construction
