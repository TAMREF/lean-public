import DirectedSteiner.Fixed.Residues
import DirectedSteiner.Fixed.Leading

/-! A regular function vanishing at infinity vanishes identically. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical WithZero

variable {K A B I : Type} [Field K] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] [Fintype I] {q : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

omit [IsDomain A] [IsDomain B] in
private theorem shifted_top (r : B) (b : Module.Basis (Fin q) A B)
    (hb : ∀ k, b k = r^k.val) (z : B) (a : A) (x : Fin q → A)
    (hz : z = ∑ k, algebraMap A B (x k) * (r + algebraMap A B a)^k.val)
    (i : Fin q) (hi : ∀ k, b.repr z k ≠ 0 → k ≤ i) :
    b.repr z i = x i := by
  let h (j : Fin q) (k : ℕ) : A := x j * a^(j.val-k) * (j.val.choose k : A)
  have hterm (j : Fin q) :
      algebraMap A B (x j) * (r + algebraMap A B a)^j.val =
      ∑ k : Fin q, algebraMap A B (h j k.val) * r^k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => algebraMap A B (h j k) * r^k) q,
      add_pow,Finset.mul_sum]
    have hn : range (j.val+1) ⊆ range q := range_mono j.isLt
    refine Eq.trans ?_ (sum_subset (f := fun k => algebraMap A B (h j k) * r^k) hn ?_)
    · refine sum_congr rfl fun k _ => ?_
      simp only [h,map_mul,map_pow,map_natCast]
      ring
    · intro k _ hk
      simp [h,Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega : j.val < k)]
  have hre : ∀ k : Fin q, b.repr z k = ∑ j, h j k.val := by
    apply (Fintype.linearIndependent_iffₛ.mp b.linearIndependent) (b.repr z)
      (fun k => ∑ j, h j k.val)
    rw [b.sum_repr,hz]
    simp only [hterm,hb,Algebra.smul_def,map_sum,Finset.sum_mul]
    exact sum_comm
  have top (k : Fin q) (hk : ∀ j, x j ≠ 0 → j ≤ k) : b.repr z k = x k := by
    rw [hre,Fintype.sum_eq_single k]
    · simp [h]
    · intro j hj
      by_cases hx : x j = 0
      · simp [h,hx]
      have hlt : j.val < k.val := lt_of_le_of_ne (hk j hx) (fun h => hj (Fin.ext h))
      simp [h,Nat.choose_eq_zero_of_lt hlt]
  apply top
  intro j hj
  obtain ⟨k,hk,hmax⟩ := exists_max_image (univ.filter fun k => x k ≠ 0) id
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hxk : ∀ l, x l ≠ 0 → l ≤ k := fun l hl => hmax l (mem_filter.mpr ⟨mem_univ _,hl⟩)
  exact (hxk j hj).trans (hi k ((top k hxk).trans_ne (mem_filter.mp hk).2))

private theorem distinct_values {i j : Fin q} {x y : ℤᵐ⁰}
    (hx : 0 < x^q * WithZero.exp (i.val : ℤ))
    (he : x^q * WithZero.exp (i.val : ℤ) = y^q * WithZero.exp (j.val : ℤ)) :
    i = j := by
  have hi : x^q ≠ 0 := fun h => hx.ne' (by rw [h,zero_mul])
  have hj : y^q ≠ 0 := fun h => hx.ne' (by rw [he,h,zero_mul])
  have ha := congrArg WithZero.log he
  rw [WithZero.log_mul hi WithZero.exp_pos.ne',WithZero.log_mul hj WithZero.exp_pos.ne',
    WithZero.log_pow,WithZero.log_pow,WithZero.log_exp,WithZero.log_exp,
    nsmul_eq_mul,nsmul_eq_mul] at ha
  have hm := congrArg (fun z : ℤ => z % q) ha
  rw [Int.mul_add_emod_self_left,Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (by omega : 0 ≤ (i.val:ℤ)) (by omega : (i.val:ℤ) < q),
    Int.emod_eq_of_lt (by omega : 0 ≤ (j.val:ℤ)) (by omega : (j.val:ℤ) < q)] at hm
  exact Fin.ext (Int.ofNat_inj.mp hm)

-- Retain the uniform hypotheses of the frozen extension step.
set_option linter.unusedSectionVars false in
theorem no_negative (hq : 2 ≤ q) (v : Valuation A ℤᵐ⁰) (w : Valuation B ℤᵐ⁰)
    (U : I → Subalgebra K A) (P : Subalgebra K A) (W : Subalgebra K B)
    (r : B) (s c : I → A)
    (hfaith : ∀ x, v x = 0 → x = 0)
    (hmap : ∀ x, w (algebraMap A B x) = (v x)^q) (hr : w r = WithZero.exp 1)
    (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = r^i.val)
    (hP : ∀ x, x ∈ P ↔ ∀ j, x ∈ U j)
    (hW : ∀ z, z ∈ W ↔ ∀ j, integralBlock q (U j) (s j) (r-algebraMap A B (c j)) z)
    (hs : ∀ j, s j ∈ U j) (hn : ∀ x ∈ P, x ≠ 0 → 1 ≤ v x) :
    ∀ z ∈ W, z ≠ 0 → 1 ≤ w z := by
  intro z hz hz'
  obtain ⟨b,hb⟩ := hb
  have hne : (b.repr z).support.Nonempty := by
    by_contra h
    apply hz'
    apply b.repr.injective
    rw [map_zero]
    ext k
    exact not_ne_iff.mp fun he => h ⟨k,Finsupp.mem_support_iff.mpr he⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ id hne
  have hi' := Finsupp.mem_support_iff.mp hi
  have hreg : b.repr z i ∈ P := by
    apply (hP _).mpr
    intro j
    obtain ⟨f,hf,he⟩ := (hW z).mp hz j
    let x : Fin q → A := fun k => twist (s j) k.val * f k
    have hshift : z = ∑ k, algebraMap A B (x k) * (r + algebraMap A B (-(c j)))^k.val := by
      rw [map_neg,← sub_eq_add_neg]
      exact he
    rw [shifted_top r b hb z _ x hshift i
      (fun k hk => hmax k (Finsupp.mem_support_iff.mpr hk))]
    apply (U j).mul_mem _ (hf i)
    unfold twist
    split
    · exact (U j).one_mem
    · exact hs j
  let t (k : Fin q) := algebraMap A B (b.repr z k) * r^k.val
  have hrepr : ∑ k, t k = z := by
    simpa only [t,hb,Algebra.smul_def] using b.sum_repr z
  have ht (k : Fin q) : w (t k) = v (b.repr z k)^q * WithZero.exp (k.val:ℤ) := by
    unfold t
    rw [map_mul,hmap,map_pow,hr,← WithZero.exp_nsmul,nsmul_eq_mul,mul_one]
  have hv : 0 < v (b.repr z i) :=
    lt_of_le_of_ne zero_le fun he => hi' (hfaith _ he.symm)
  obtain ⟨k,hk,hbest⟩ := exists_max_image (univ : Finset (Fin q)) (fun k => w (t k))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  have hp : 0 < w (t k) := by
    apply lt_of_lt_of_le _ (hbest i (mem_univ _))
    rw [ht]
    exact mul_pos (pow_pos hv q) WithZero.exp_pos
  have hw : w z = w (t k) := by
    rw [← hrepr]
    apply w.map_sum_eq_of_lt hk
    intro j hj
    refine lt_of_le_of_ne (hbest j (mem_sdiff.mp hj).1) ?_
    intro he
    have hkj : k = j := by
      apply distinct_values (x:=v (b.repr z k)) (y:=v (b.repr z j))
      · rwa [← ht]
      · rw [← ht,← ht,he]
    exact (mem_sdiff.mp hj).2 (mem_singleton.mpr hkj.symm)
  rw [hw]
  apply le_trans _ (hbest i (mem_univ _))
  rw [ht]
  apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hn _ hreg hi'))
  exact (show (1:ℤᵐ⁰) = WithZero.exp (0:ℤ) by simp).trans_le
    (WithZero.exp_le_exp.mpr (by omega))

end DirectedSteiner.Fixed.Split
