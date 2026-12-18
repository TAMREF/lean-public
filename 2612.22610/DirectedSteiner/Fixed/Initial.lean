import DirectedSteiner.Fixed.Ball
import DirectedSteiner.Fixed.ZeroPath

/-! The polynomial chart at the bottom of the tower. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset Polynomial
open scoped Classical WithZero

variable {K : Type} [Field K] [Fintype K] {q : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

private theorem trace_power (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    ∃ p e : ℕ, p.Prime ∧ CharP K p ∧ q = p^e ∧ 0 < e := by
  obtain ⟨p,hchar,n,hp,hcard⟩ := FiniteField.card' K
  have hdiv : q ∣ p^(n:ℕ) := by
    rw [← hcard,hK]
    exact dvd_pow_self _ (by decide)
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  refine ⟨p,e,hp,hchar,he,?_⟩
  by_contra! hn
  rw [show e = 0 by omega,pow_zero] at he
  omega

omit [Fintype K] in
private theorem series_trace_ne (hq : 2 ≤ q) :
    (seriesX K)^q + seriesX K ≠ 0 := by
  have hu : IsUnit ((PowerSeries.X : PowerSeries K)^(q-1)+1) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_add,map_pow,PowerSeries.constantCoeff_X,zero_pow (by omega : q-1 ≠ 0),zero_add,map_one]
    exact isUnit_one
  have h : (PowerSeries.X : PowerSeries K)^q + PowerSeries.X ≠ 0 := by
    have hx := mul_ne_zero (PowerSeries.X_ne_zero (R:=K)) hu.ne_zero
    rwa [mul_add,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q),mul_one] at hx
  rw [seriesX,← map_pow,← map_add]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h

omit [Fintype K] in
private theorem branch_polynomial {A : Type} [CommRing A] [Algebra K A] [Algebra K[X] A]
    [IsScalarTower K K[X] A] {φ : A →ₐ[K] SeriesField K} {c : K}
    (hc : hasValue φ (algebraMap K[X] A X) c) (P : K[X]) :
    hasValue φ (algebraMap K[X] A P) (P.eval c) := by
  obtain ⟨f,hf,h₀⟩ := hc
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    obtain ⟨g,hg,h₁⟩ := ihP
    obtain ⟨h,hh,h₂⟩ := ihQ
    exact ⟨g+h,by rw [map_add,hg,hh,map_add,map_add],by rw [map_add,h₁,h₂,eval_add]⟩
  | monomial n a =>
    refine ⟨PowerSeries.C a * f^n,?_,?_⟩
    · rw [map_mul,map_pow,hf,PowerSeries.C_eq_algebraMap,← IsScalarTower.algebraMap_apply,
        ← C_mul_X_pow_eq_monomial,map_mul,map_pow,C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply,map_mul,map_pow,φ.commutes]
    · rw [map_mul,map_pow,h₀,PowerSeries.constantCoeff_C,eval_monomial]

private theorem trace_dvd (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    (P : K[X]) (h : ∀ c : K, c^q+c = 0 → P.eval c = 0) :
    X^q + X ∣ P := by
  obtain ⟨p,e,hp,hchar,he,he'⟩ := trace_power hq hK
  have hf := Hermitian.trace_count hp he he' hK (0:K) (zero_pow (by omega))
  let T := (X^q + X : K[X])
  have hmon : T.Monic := monic_X_pow_add (by rw [degree_X]; exact_mod_cast hq)
  have hdeg : T.natDegree = q := by
    rw [show T = X^q+X by rfl,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    exact hq
  have hne : T ≠ 1 := fun ht => by rw [ht,natDegree_one] at hdeg; omega
  apply (modByMonic_eq_zero_iff_dvd hmon).mp
  by_contra hen
  have hall : (Hermitian.fibre q (0:K)).val ⊆ (P %ₘ T).roots := by
    intro c hc
    have hc' : c^q+c = 0 := (mem_filter.mp hc).2
    apply (mem_roots hen).mpr
    have hev : T.eval c = 0 := by simp [T,hc']
    have hh := congrArg (eval c) (modByMonic_add_div P T)
    rwa [eval_add,eval_mul,hev,zero_mul,add_zero,h c hc'] at hh
  exact (natDegree_modByMonic_lt P hmon hne).not_ge
    (hdeg.trans_le (hf.symm.trans_le (card_le_degree_of_subset_roots hall)))

private theorem valuation_power {A : Type} [CommRing A] [Algebra K A]
    (v : Valuation A ℤᵐ⁰) {x : A} (hx : v x = WithZero.exp 1)
    (i : ℕ) {a : K} (ha : a ≠ 0) :
    v (a • x^i) = WithZero.exp (i:ℤ) := by
  have hv : v (algebraMap K A a) = 1 := by
    have hk := Fintype.one_lt_card (α:=K)
    have he : v (algebraMap K A a)^(Fintype.card K-1) = 1^(Fintype.card K-1) := by
      rw [← map_pow,← map_pow,FiniteField.pow_card_sub_one_eq_one a ha,map_one,map_one,one_pow]
    have hn : Fintype.card K-1 ≠ 0 := by omega
    exact le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le hn).mp he.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le hn).mp he.ge)
  rw [Algebra.smul_def,map_mul,hv,one_mul,map_pow,hx,
    ← WithZero.exp_nsmul,nsmul_eq_mul,mul_one]

private theorem valuation_polynomial {A : Type} [CommRing A] [Algebra K A]
    [Algebra K[X] A] [IsScalarTower K K[X] A]
    (v : Valuation A ℤᵐ⁰) (hx : v (algebraMap K[X] A X) = WithZero.exp 1)
    {P : K[X]} (hp : P ≠ 0) :
    v (algebraMap K[X] A P) = WithZero.exp (P.natDegree:ℤ) := by
  let x := algebraMap K[X] A X
  have repr : algebraMap K[X] A P =
      ∑ i ∈ range (P.natDegree+1), P.coeff i • x^i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_pow,C_eq_algebraMap,← IsScalarTower.algebraMap_apply,Algebra.smul_def]
  have ht : v (P.coeff P.natDegree • x^P.natDegree) = WithZero.exp (P.natDegree:ℤ) :=
    valuation_power v hx _ (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)
  rw [repr]
  refine (v.map_sum_eq_of_lt (mem_range.mpr (Nat.lt_succ_self _)) ?_).trans ht
  intro i hi
  rw [ht]
  by_cases h : P.coeff i = 0
  · rw [h,zero_smul,map_zero]; exact WithZero.exp_pos
  rw [valuation_power v hx i h,WithZero.exp_lt_exp]
  simp only [mem_sdiff,mem_range,mem_singleton] at hi
  omega

private theorem dimension_by_powers {A : Type} [CommRing A] [Algebra K A]
    (v : Valuation A ℤᵐ⁰) (x : A) (hx : v x = WithZero.exp 1) (u : ℕ)
    (S : Submodule K A) (hS : Module.Finite K S)
    (hs : ∀ i : Fin (u+1), x^i.val ∈ S) :
    u+1 ≤ Module.finrank K S := by
  let b (i : Fin (u+1)) : S := ⟨x^i.val,hs i⟩
  suffices hi : LinearIndependent K b by
    exact (Fintype.card_fin (u+1)).symm.trans_le hi.fintype_card_le_finrank
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra h
  let s := univ.filter fun j => g j ≠ 0
  obtain ⟨j,hj,hmax⟩ := exists_max_image s Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hj' : g j ≠ 0 := (mem_filter.mp hj).2
  have hv : v (∑ k, g k • x^k.val) = WithZero.exp (j.val:ℤ) := by
    refine (v.map_sum_eq_of_lt (mem_univ j) ?_).trans (valuation_power v hx _ hj')
    intro k hk
    rw [valuation_power v hx _ hj']
    by_cases h' : g k = 0
    · rw [h',zero_smul,map_zero]; exact WithZero.exp_pos
    have hk' := hmax k (mem_filter.mpr ⟨mem_univ _,h'⟩)
    have hne : k ≠ j := by simpa using (mem_sdiff.mp hk).2
    rw [valuation_power v hx _ h',WithZero.exp_lt_exp]
    omega
  have hz : (∑ k, g k • x^k.val) = 0 := by
    have hh := congrArg S.subtype hg
    rw [map_sum,map_zero] at hh
    exact hh
  rw [hz,map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

theorem initial_branches (K : Type) [Field K] [Fintype K] (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    let B := Localization.Away (X^q + X : K[X])
    let x := algebraMap K[X] B X
    ∃ φ : K → B →ₐ[K] SeriesField K, ∀ c : K, c^q+c = 0 →
      φ c x = seriesX K + algebraMap K (SeriesField K) c ∧ hasValue (φ c) x c ∧
      φ c (x^q+x) = (seriesX K)^q + seriesX K := by
  intro B x
  obtain ⟨p,e,hp,hchar,he,_⟩ := trace_power hq hK
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (SeriesField K) p :=
    charP_of_injective_algebraMap (algebraMap K (SeriesField K)).injective p
  let b (c : K) := if c^q + c = 0 then c else 0
  have hb (c : K) : b c^q + b c = 0 := by
    unfold b
    split
    · assumption
    · rw [zero_pow (by omega : q ≠ 0),zero_add]
  let r (c : K) := seriesX K + algebraMap K (SeriesField K) (b c)
  have hr (c : K) : r c ^ q + r c = (seriesX K)^q + seriesX K := by
    have hpow (u v : SeriesField K) : (u+v)^q = u^q+v^q := by rw [he,add_pow_char_pow]
    unfold r
    rw [hpow,add_add_add_comm,← map_pow,← map_add,hb,map_zero,add_zero]
  have hu (c : K) : IsUnit (aeval (r c) (X^q + X : K[X])) := by
    rw [map_add,map_pow,aeval_X,hr]
    exact isUnit_iff_ne_zero.mpr (series_trace_ne hq)
  let φ (c : K) : B →ₐ[K] SeriesField K :=
    IsLocalization.Away.liftAlgHom (X^q + X : K[X]) (hu c)
  have hx (c : K) : φ c x = r c := by
    unfold φ x
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    exact aeval_X _
  refine ⟨φ,?_⟩
  intro c hc
  have he : φ c x = seriesX K + algebraMap K (SeriesField K) c := by
    rw [hx]
    simp only [r,b,ite_eq_left hc]
  refine ⟨he,⟨PowerSeries.X+PowerSeries.C c,?_,?_⟩,?_⟩
  · rw [he,map_add,PowerSeries.C_eq_algebraMap,← IsScalarTower.algebraMap_apply]
    rfl
  · rw [map_add,PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_C,zero_add]
  · rw [map_add,map_pow,hx,hr]

theorem initial_regularity (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    let B := Localization.Away (X^q + X : K[X])
    let x := algebraMap K[X] B X
    ∀ φ : K → B →ₐ[K] SeriesField K, (∀ c : K, c^q+c = 0 → hasValue (φ c) x c) →
      ∀ z, z ∈ (IsScalarTower.toAlgHom K K[X] B).range ↔
        ∀ c : K, c^q+c = 0 → z ∈ regularAt (φ c) := by
  intro B x φ hφ z
  constructor
  · rintro ⟨P,rfl⟩ c hc
    exact (value_regular (branch_polynomial (hφ c hc) P)).1
  intro hz
  let T := (X^q + X : K[X])
  let t := algebraMap K[X] B T
  have hu : IsUnit t := IsLocalization.Away.algebraMap_isUnit T
  obtain ⟨n,P,hP⟩ := IsLocalization.Away.surj T z
  change z * t^n = algebraMap K[X] B P at hP
  induction n generalizing P with
  | zero =>
    rw [pow_zero,mul_one] at hP
    exact ⟨P,hP.symm⟩
  | succ n ih =>
    have dvd : T ∣ P := by
      apply trace_dvd hq hK
      intro c hc
      obtain ⟨g,hg,hg₀⟩ := branch_polynomial (hφ c hc) P
      obtain ⟨f,hf,hf₀⟩ := branch_polynomial (hφ c hc) T
      obtain ⟨u,hu⟩ := hz c hc
      have hg' : g = u * f^(n+1) := by
        apply IsFractionRing.injective (PowerSeries K) (SeriesField K)
        change algebraMap (PowerSeries K) (SeriesField K) u = φ c z at hu
        rw [map_mul,map_pow,hg,hu,hf,← hP,map_mul,map_pow]
      have hf' : PowerSeries.constantCoeff f = 0 := by simpa [T,hc] using hf₀
      rw [← hg₀,hg',map_mul,map_pow,hf',zero_pow (Nat.succ_ne_zero _),mul_zero]
    obtain ⟨Q,hQ⟩ := dvd
    apply ih Q
    apply hu.mul_left_cancel
    rw [pow_succ',mul_left_comm z,hQ,map_mul] at hP
    exact hP

theorem initial_dimension (hq : 2 ≤ q) :
    let B := Localization.Away (X^q + X : K[X])
    let P := (IsScalarTower.toAlgHom K K[X] B).range
    ∀ C : Chart K B q 0, C.x 0 = algebraMap K[X] B X →
      (∀ x ∈ P, x ≠ 0 → 1 ≤ C.v x) ∧
      (∀ u, u+1 ≤ Module.finrank K (ball P C.v (bounded_constants C.v) u)) ∧
      ∀ x, ∃ n : ℕ, ((C.x 0)^q + C.x 0)^n * x ∈ P := by
  intro B P C hx
  have hv : C.v (algebraMap K[X] B X) = WithZero.exp 1 := by
    rw [← hx,C.infinity]
    simp
  have hmin : ∀ x ∈ P, x ≠ 0 → 1 ≤ C.v x := by
    rintro _ ⟨p,rfl⟩ hp
    have hn : p ≠ 0 := fun h => hp (by rw [h,map_zero])
    change 1 ≤ C.v (algebraMap K[X] B p)
    rw [valuation_polynomial C.v hv hn,
      ← WithZero.exp_zero,WithZero.exp_le_exp]
    exact Nat.cast_nonneg _
  refine ⟨hmin,?_,?_⟩
  · intro u
    have hfin := (ball_dimension P C.v (bounded_constants C.v)
      (base_infinity hq C hx) hmin u).1
    apply dimension_by_powers C.v _ hv u _ hfin
    intro i
    refine ⟨P.pow_mem (show algebraMap K[X] B X ∈ P from ⟨X,rfl⟩) _,?_⟩
    rw [map_pow,hv,← WithZero.exp_nsmul,nsmul_eq_mul,mul_one,WithZero.exp_le_exp]
    omega
  · intro y
    obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj (X^q+X : K[X]) y
    refine ⟨n,p,?_⟩
    change algebraMap K[X] B p = (C.x 0 ^ q + C.x 0) ^ n * y
    rw [← hp,map_add,map_pow,hx,mul_comm]

end DirectedSteiner.Fixed.Split
