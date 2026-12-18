import DirectedSteiner.Fixed.Coordinates

/-! The residue field at the point at infinity is the constant field. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset Polynomial
open scoped Classical WithZero

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {q d : ℕ}

def RationalInfinity (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R]
    (v : Valuation R ℤᵐ⁰) : Prop :=
  ∀ x y : R, x ≠ 0 → v x = v y → ∃ c : K, v (x - c • y) < v x

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

private theorem power_injective {n : ℕ} (hn : n ≠ 0) {x y : ℤᵐ⁰}
    (he : x^n = y^n) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le hn).mp he.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le hn).mp he.ge)

private theorem value_const [Fintype K] (v : Valuation A ℤᵐ⁰) {c : K} (hc : c ≠ 0) :
    v (algebraMap K A c) = 1 := by
  have hk := Fintype.one_lt_card (α:=K)
  apply power_injective (n:=Fintype.card K - 1) (by omega)
  rw [← map_pow,← map_pow,FiniteField.pow_card_sub_one_eq_one c hc,map_one,map_one,one_pow]

omit [Algebra K A] in
private theorem top_term {ι S : Type} (v : Valuation A ℤᵐ⁰) (s : Finset ι)
    (hs : s.Nonempty) (t : ι → S → A)
    (sep : ∀ i j u w, 0 < v (t i u) → v (t i u) = v (t j w) → i = j)
    (f : ι → S) {x : A} (hx : 0 < v x) (h : ∑ i ∈ s, t i (f i) = x) :
    ∃ i ∈ s, v (t i (f i)) = v x ∧ ∀ j ∈ s, j ≠ i → v (t j (f j)) < v x := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image s (fun i => v (t i (f i))) hs
  have hm : v x ≤ v (t i (f i)) := by
    rw [← h]
    exact v.map_sum_le hmax
  have lt (j : ι) (hj : j ∈ s) (hne : j ≠ i) : v (t j (f j)) < v (t i (f i)) :=
    lt_of_le_of_ne (hmax j hj) (fun he => hne (sep _ _ _ _ ((hx.trans_le hm).trans_eq he.symm) he))
  have he : v x = v (t i (f i)) := by
    rw [← h]
    apply v.map_sum_eq_of_lt hi
    intro j hj
    exact lt j (mem_sdiff.mp hj).1 (by simpa using (mem_sdiff.mp hj).2)
  exact ⟨i,hi,he.symm,fun j hj hne => (lt j hj hne).trans_eq he.symm⟩

private theorem cancel_terms [Fintype K] {ι S : Type} (v : Valuation A ℤᵐ⁰) (s : Finset ι)
    (hs : s.Nonempty) (t : ι → S → A)
    (sep : ∀ i j u w, 0 < v (t i u) → v (t i u) = v (t j w) → i = j)
    (drop : ∀ i u w, 0 < v (t i u) → v (t i u) = v (t i w) →
      ∃ c : K, v (t i u - c • t i w) < v (t i u))
    (f g : ι → S) {x y : A} (hx : 0 < v x) (he : v x = v y)
    (hf : ∑ i ∈ s, t i (f i) = x) (hg : ∑ i ∈ s, t i (g i) = y) :
    ∃ c : K, v (x - c • y) < v x := by
  obtain ⟨i,_,hi,hix⟩ := top_term v s hs t sep f hx hf
  obtain ⟨j,_,hj,hjy⟩ := top_term v s hs t sep g (hx.trans_eq he) hg
  have hp := hx.trans_eq hi.symm
  have ht := hi.trans (he.trans hj.symm)
  obtain rfl := sep _ _ _ _ hp ht
  obtain ⟨c,hc⟩ := drop _ _ _ hp ht
  refine ⟨c,?_⟩
  conv_lhs => rw [← hf,← hg,Finset.smul_sum,← sum_sub_distrib]
  apply v.map_sum_lt' hx
  intro k hk
  by_cases hki : k = i
  · subst k
    exact hc.trans_eq hi
  apply v.map_sub_lt (hix k hk hki)
  by_cases hz : c = 0
  · rwa [hz,zero_smul,map_zero]
  rw [Algebra.smul_def,map_mul,value_const v hz,one_mul,he]
  exact hjy k hk hki

private theorem polynomial_cancel [Fintype K] {R : Type} [CommRing R]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    (v : Valuation R ℤᵐ⁰) (hv : v (algebraMap K[X] R X) = WithZero.exp 1)
    (P Q : K[X]) (hp : 0 < v (algebraMap K[X] R P))
    (he : v (algebraMap K[X] R P) = v (algebraMap K[X] R Q)) :
    ∃ c : K, v (algebraMap K[X] R P - c • algebraMap K[X] R Q) < v (algebraMap K[X] R P) := by
  let n := max P.natDegree Q.natDegree + 1
  let t (i : ℕ) (a : K) := algebraMap K R a * (algebraMap K[X] R X)^i
  have repr (p : K[X]) (h : p.natDegree < n) :
      ∑ i ∈ range n, t i (p.coeff i) = algebraMap K[X] R p := by
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow' h,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_pow,C_eq_algebraMap,← IsScalarTower.algebraMap_apply]
  have nz (i : ℕ) (a : K) (ha : 0 < v (t i a)) : a ≠ 0 := by
    intro h
    simp [t,h] at ha
  have value (i : ℕ) (a : K) (ha : 0 < v (t i a)) :
      v (t i a) = WithZero.exp (i:ℤ) := by
    unfold t
    rw [map_mul,value_const v (nz i a ha),one_mul,map_pow,hv,
      ← WithZero.exp_nsmul,nsmul_eq_mul,mul_one]
  refine cancel_terms v (range n) ⟨0,mem_range.mpr (by unfold n; omega)⟩
    t ?_ ?_ P.coeff Q.coeff hp he (repr P (by unfold n; omega)) (repr Q (by unfold n; omega))
  · intro i j a b ha h
    have hb := ha.trans_eq h
    rw [value i a ha,value j b hb] at h
    exact Int.ofNat_inj.mp (WithZero.exp_injective h)
  · intro i a b ha h
    have hb := nz i b (ha.trans_eq h)
    refine ⟨a/b,?_⟩
    have hc : (a/b) • t i b = t i a := by
      unfold t
      rw [Algebra.smul_def,← mul_assoc,← map_mul,div_mul_cancel₀ _ hb]
    rwa [hc,sub_self,map_zero]

private theorem residue_unique {i j : Fin q} {x y : ℤᵐ⁰}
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

theorem base_infinity [Fintype K] (hq : 2 ≤ q) :
    let B := Localization.Away (X^q + X : K[X])
    ∀ C : Chart K B q 0, C.x 0 = algebraMap K[X] B X → RationalInfinity K C.v := by
  intro B C hX x y hx he
  let f : K[X] := X^q + X
  let g := algebraMap K[X] B
  have hf : f ≠ 0 := (monic_X_pow_add (p := (X:K[X])) (n := q) (by
    rw [degree_X]
    exact_mod_cast (show 1 < q by omega))).ne_zero
  let _ : IsDomain B := IsLocalization.Away.isDomain B hf
  have hv : C.v (g X) = WithZero.exp 1 := by
    simpa [g,← hX] using C.infinity 0
  have hu : IsUnit (g f) := IsLocalization.Away.algebraMap_isUnit f
  obtain ⟨n,P,hP⟩ := IsLocalization.Away.surj f x
  obtain ⟨m,Q,hQ⟩ := IsLocalization.Away.surj f y
  let z := (g f)^n * (g f)^m
  have hz : 0 < C.v z := lt_of_le_of_ne zero_le fun h =>
    ((hu.pow n).mul (hu.pow m)).ne_zero (C.faithful z h.symm)
  have hxp : x*z = g (P*f^m) := by
    unfold z g
    rw [← mul_assoc,hP,map_mul,map_pow]
  have hyp : y*z = g (Q*f^n) := by
    unfold z g
    rw [mul_comm (_^n),← mul_assoc,hQ,map_mul,map_pow]
  have hpos : 0 < C.v x := lt_of_le_of_ne zero_le (fun h => hx (C.faithful _ h.symm))
  have hp : 0 < C.v (g (P*f^m)) := by
    rw [← hxp,map_mul]
    exact mul_pos hpos hz
  have heq : C.v (g (P*f^m)) = C.v (g (Q*f^n)) := by
    rw [← hxp,← hyp,C.v.map_mul x z,C.v.map_mul y z,he]
  obtain ⟨c,hc⟩ := polynomial_cancel C.v hv (P*f^m) (Q*f^n) hp heq
  refine ⟨c,(mul_lt_mul_iff_left₀ hz).mp ?_⟩
  rw [← map_mul,← map_mul,sub_mul,smul_mul_assoc,hxp,hyp]
  exact hc

theorem next_infinity [Fintype K] [IsDomain A] (hq : 2 ≤ q) (C : Chart K A q d)
    (hc : RationalInfinity K C.v) (a : A) :
    let B := AdjoinRoot (relation q a)
    ∀ D : Chart K B q (d+1), D.x (Fin.last (d+1)) = AdjoinRoot.root (relation q a) →
      (∀ y, D.v (algebraMap A B y) = (C.v y)^q) → RationalInfinity K D.v := by
  intro B D hX hbase x y hx he
  have hm : (relation q a).Monic := by
    rw [relation,add_sub_assoc]
    apply monic_X_pow_add
    rw [degree_X_sub_C]
    exact_mod_cast (show 1 < q by omega)
  have hd : (relation q a).natDegree = q := by
    rw [relation,add_sub_assoc,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X_pow,natDegree_X_sub_C]
    omega
  let r := AdjoinRoot.root (relation q a)
  have hr : D.v r = WithZero.exp 1 := by
    simpa [hX,r] using D.infinity (Fin.last (d+1))
  let b := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have hb (i : Fin q) : b i = r^i.val := by
    unfold b
    rw [Module.Basis.reindex_apply,(AdjoinRoot.powerBasis' hm).basis_eq_pow]
    rfl
  let t (i : Fin q) (u : A) := algebraMap A B u * r^i.val
  have repr (z : B) : ∑ i, t i (b.repr z i) = z := by
    simpa only [t,hb,Algebra.smul_def] using b.sum_repr z
  have ht (i : Fin q) (u : A) :
      D.v (t i u) = C.v u^q * WithZero.exp (i.val:ℤ) := by
    unfold t
    rw [map_mul,hbase,map_pow,hr,← WithZero.exp_nsmul,nsmul_eq_mul,mul_one]
  have hp : 0 < D.v x := lt_of_le_of_ne zero_le (fun h => hx (D.faithful _ h.symm))
  have hn : q ≠ 0 := by omega
  refine cancel_terms D.v univ ⟨⟨0,by omega⟩,mem_univ _⟩ t ?_ ?_
    (b.repr x) (b.repr y) hp he (repr x) (repr y)
  · intro i j u w hu h
    rw [ht] at hu
    rw [ht,ht] at h
    exact residue_unique hu h
  · intro i u w hu h
    have hnz : u ≠ 0 := by
      intro hz
      simp [t,hz] at hu
    rw [ht,ht] at h
    have heq := power_injective hn (mul_right_cancel₀ WithZero.exp_pos.ne' h)
    obtain ⟨c,hc'⟩ := hc u w hnz heq
    refine ⟨c,?_⟩
    have hec : t i u - c • t i w = t i (u - c • w) := by
      unfold t
      rw [map_sub,sub_mul,← smul_mul_assoc]
      rw [Algebra.smul_def c w,map_mul,← IsScalarTower.algebraMap_apply,Algebra.smul_def]
    rw [hec,ht,ht]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hc' zero_le hn) WithZero.exp_pos

end DirectedSteiner.Fixed.Split
