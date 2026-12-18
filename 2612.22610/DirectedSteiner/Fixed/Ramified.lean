import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.WithZero
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset Polynomial
open scoped Classical WithZero
variable {A : Type} [CommRing A] [IsDomain A] {q : ℕ}

def relation (q : ℕ) (a : A) := (X^q + X - C a : Polynomial A)

set_option maxHeartbeats 6000000

private theorem leading_add {B : Type} [AddCommGroup B] (w : B → ℤᵐ⁰)
    (hn : ∀ x, w (-x) = w x) (hh : ∀ x y, w (x+y) ≤ max (w x) (w y))
    {x y : B} (h : w y < w x) : w (x+y) = w x := by
  apply le_antisymm ((hh x y).trans (max_eq_left h.le).le)
  have ht := hh (x+y) (-y)
  rw [add_neg_cancel_right,hn] at ht
  exact (le_max_iff.mp ht).resolve_right h.not_ge

private theorem leading_sum {B ι : Type} [AddCommGroup B] [Fintype ι]
    (w : B → ℤᵐ⁰) (hz : w 0 = 0) (hn : ∀ x, w (-x) = w x)
    (hh : ∀ x y, w (x+y) ≤ max (w x) (w y))
    (f : ι → B) (i : ι) (hi : 0 < w (f i)) (h : ∀ j, j ≠ i → w (f j) < w (f i)) :
    w (∑ j, f j) = w (f i) := by
  have hr (s : Finset ι) (hs : i ∉ s) : w (∑ j ∈ s, f j) < w (f i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty,hz] using hi
    | @insert j s hj ih =>
      simp only [mem_insert,not_or] at hs
      rw [sum_insert hj]
      exact (hh ..).trans_lt (max_lt (h j (Ne.symm hs.1)) (ih hs.2))
  rw [← add_sum_erase _ f (mem_univ i)]
  exact leading_add w hn hh (hr _ (notMem_erase _ _))

private theorem weight_residue {i j : Fin q} {x y : ℤᵐ⁰}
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

omit [IsDomain A] in
private theorem extended_monomial {B : Type} [CommRing B] [Algebra A B]
    (hq : 2 ≤ q) (a : A) (v : Valuation A ℤᵐ⁰) (hf : ∀ x, v x = 0 → x = 0)
    (ha : v a = WithZero.exp 1) (r : B) (hr : r^q+r = algebraMap A B a)
    (w : B → ℤᵐ⁰) (hz : w 0 = 0) (hn : ∀ x, w (-x) = w x)
    (hh : ∀ x y, w (x+y) ≤ max (w x) (w y))
    (hw : ∀ (c : A) (k : ℕ), k < q →
      w (algebraMap A B c * r^k) = v c ^ q * WithZero.exp (k:ℤ))
    (c : A) (k : ℕ) (hk : k + 1 < q + q) :
    w (algebraMap A B c * r^k) = v c ^ q * WithZero.exp (k:ℤ) := by
  by_cases hsmall : k < q
  · exact hw c k hsmall
  by_cases hc : c = 0
  · simp [hc,hz,zero_pow (by omega : q ≠ 0)]
  let t := k-q
  have ht : k = q+t := by unfold t; omega
  have ht' : t+1 < q := by omega
  have hcv : 0 < v c := lt_of_le_of_ne zero_le (fun h => hc (hf c h.symm))
  have hmul : algebraMap A B c * r^k =
      algebraMap A B (c*a) * r^t + -(algebraMap A B c * r^(t+1)) := by
    rw [ht,pow_add,map_mul,← hr,pow_succ]
    ring
  have htop : w (algebraMap A B (c*a) * r^t) = v c^q * WithZero.exp (k:ℤ) := by
    rw [hw _ _ (by omega),map_mul,ha,mul_pow,← WithZero.exp_nsmul,nsmul_eq_mul,
      mul_one,mul_assoc,← WithZero.exp_add,← Nat.cast_add,← ht]
  rw [hmul,leading_add w hn hh,htop]
  rw [hn,hw _ _ ht',htop]
  exact mul_lt_mul_of_pos_left (WithZero.exp_lt_exp.mpr (by omega)) (pow_pos hcv q)

omit [IsDomain A] in
private theorem extend_weight {B : Type} [CommRing B] [Algebra A B]
    (hq : 2 ≤ q) (a : A) (v : Valuation A ℤᵐ⁰) (hf : ∀ x, v x = 0 → x = 0)
    (ha : v a = WithZero.exp 1) (r : B) (hr : r^q+r = algebraMap A B a)
    (b : Module.Basis (Fin q) A B) (hb : ∀ i, b i = r^i.val) :
    IsDomain B ∧ ∃ w : Valuation B ℤᵐ⁰, (∀ x, w x = 0 → x = 0) ∧
    (∀ x, w (algebraMap A B x) = (v x)^q) ∧ w r = WithZero.exp 1 := by
  let : NeZero q := ⟨by omega⟩
  let coeff (x : B) (i : Fin q) := b.repr x i
  let μ (x : B) (i : Fin q) := v (coeff x i)^q * WithZero.exp (i.val:ℤ)
  let w (x : B) := univ.sup (μ x)
  have hle (x : B) (i : Fin q) : μ x i ≤ w x := le_sup (mem_univ i)
  have hz : w 0 = 0 := by
    apply le_antisymm _ zero_le
    exact Finset.sup_le_iff.mpr (by simp [μ,coeff,zero_pow (by omega : q ≠ 0)])
  have hn (x : B) : w (-x) = w x := by
    simp [w,μ,coeff,v.map_neg]
  have hh (x y : B) : w (x+y) ≤ max (w x) (w y) := by
    apply Finset.sup_le_iff.mpr
    intro i _
    have hv : v (coeff (x+y) i) ≤ max (v (coeff x i)) (v (coeff y i)) := by
      simpa only [coeff,map_add,add_apply] using map_add_le_max v (coeff x i) (coeff y i)
    rcases le_max_iff.mp hv with h | h
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h q)
        WithZero.exp_pos.le).trans ((hle x i).trans (le_max_left ..))
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h q)
        WithZero.exp_pos.le).trans ((hle y i).trans (le_max_right ..))
  have hnull (x : B) (hx : w x = 0) : x = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    have ht : μ x i = 0 := le_antisymm ((hle x i).trans hx.le) zero_le
    exact hf _ (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ht).resolve_right WithZero.exp_pos.ne'))
  have hw (c : A) (k : ℕ) (hk : k < q) :
      w (algebraMap A B c * r^k) = v c ^ q * WithZero.exp (k:ℤ) := by
    let i : Fin q := ⟨k,hk⟩
    have hc : b.repr (algebraMap A B c * r^k) = Finsupp.single i c := by
      change b.repr (algebraMap A B c * r^i.val) = _
      rw [← hb,← Algebra.smul_def,map_smul,b.repr_self]
      simp
    apply le_antisymm
    · apply Finset.sup_le_iff.mpr
      intro j _
      by_cases he : i = j
      · subst j; simp [μ,coeff,hc,i]
      · simp [μ,coeff,hc,he,zero_pow (by omega : q ≠ 0)]
    · apply le_sup_of_le (mem_univ i)
      simp [μ,coeff,hc,i]
  have hbase (c : A) : w (algebraMap A B c) = v c^q := by
    simpa using hw c 0 (by omega)
  have h1 : w 1 = 1 := by simpa using hbase 1
  have hroot : w r = WithZero.exp 1 := by simpa using hw 1 1 hq
  have hpos (x : B) (hx : x ≠ 0) : 0 < w x :=
    lt_of_le_of_ne zero_le (fun h => hx (hnull _ h.symm))
  have hbest (x : B) (hx : x ≠ 0) :
      ∃ i, μ x i = w x ∧ ∀ j, j ≠ i → μ x j < w x := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (μ x) univ_nonempty
    have ht : μ x i = w x := le_antisymm (hle x i) (Finset.sup_le_iff.mpr hi)
    refine ⟨i,ht,fun j hj => lt_of_le_of_ne (hle x j) (fun he => hj ?_)⟩
    exact weight_residue ((hpos x hx).trans_le he.ge) (he.trans ht.symm)
  let term (x : B) (i : Fin q) := algebraMap A B (coeff x i) * r^i.val
  have hrepr (x : B) : ∑ i, term x i = x := by
    simpa only [term,coeff,hb,Algebra.smul_def] using b.sum_repr x
  have hpair (x y : B) (i j : Fin q) :
      w (term x i * term y j) = μ x i * μ y j := by
    have hw' := extended_monomial hq a v hf ha r hr w hz hn hh hw
    unfold term μ
    rw [mul_mul_mul_comm,← map_mul,← pow_add,hw' _ _ (by omega),map_mul,mul_pow,
      Nat.cast_add,WithZero.exp_add,mul_mul_mul_comm]
  have hprod (x y : B) : w (x*y) = w x * w y := by
    by_cases hx : x = 0
    · simp [hx,hz]
    by_cases hy : y = 0
    · simp [hy,hz]
    obtain ⟨i,hi,hix⟩ := hbest x hx
    obtain ⟨j,hj,hjy⟩ := hbest y hy
    let f (k : Fin q × Fin q) := term x k.1 * term y k.2
    have hsum : ∑ k, f k = x*y := by
      simp only [Fintype.sum_prod_type,f,← Finset.mul_sum,← Finset.sum_mul,hrepr]
    have htop : w (f (i,j)) = w x * w y := by
      change w (term x i * term y j) = _
      rw [hpair,hi,hj]
    rw [← hsum,leading_sum w hz hn hh f (i,j),htop]
    · rw [htop]
      exact mul_pos (hpos x hx) (hpos y hy)
    · rintro ⟨s,t⟩ hne
      rw [htop]
      change w (term x s * term y t) < _
      rw [hpair]
      by_cases he : s = i
      · subst s
        rw [hi]
        exact mul_lt_mul_of_pos_left (hjy t (fun h => hne (by rw [h]))) (hpos x hx)
      · exact (mul_le_mul_of_nonneg_left (hle y t) zero_le).trans_lt
          (mul_lt_mul_of_pos_right (hix s he) (hpos y hy))
  let w' : Valuation B ℤᵐ⁰ := {
    toFun := w
    map_zero' := hz
    map_one' := h1
    map_mul' := hprod
    map_add_le_max' := hh }
  refine ⟨?_,w',hnull,hbase,hroot⟩
  let : Nontrivial B := ⟨0,1,fun h => zero_ne_one (hz.symm.trans ((congrArg w h).trans h1))⟩
  let : NoZeroDivisors B := ⟨fun {x y} he => by
    have hm := hprod x y
    rw [he,hz] at hm
    exact (mul_eq_zero.mp hm.symm).imp (hnull x) (hnull y)⟩
  exact NoZeroDivisors.to_isDomain _

theorem ramified (hq : 2 ≤ q) (a : A) (v : Valuation A ℤᵐ⁰)
    (hf : ∀ x, v x = 0 → x = 0) (ha : v a = WithZero.exp 1) :
    IsDomain (AdjoinRoot (relation q a)) ∧
    ∃ w : Valuation (AdjoinRoot (relation q a)) ℤᵐ⁰,
      (∀ x, w x = 0 → x = 0) ∧
      (∀ x, w (AdjoinRoot.of (relation q a) x) = (v x)^q) ∧
      w (AdjoinRoot.root (relation q a)) = WithZero.exp 1 := by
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
  have hr : r^q+r = AdjoinRoot.of (relation q a) a := by
    have he := AdjoinRoot.eval₂_root (relation q a)
    apply sub_eq_zero.mp
    change Polynomial.eval₂ (AdjoinRoot.of (relation q a)) r (X^q + X - C a) = 0 at he
    rw [eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at he
    exact he
  let b := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have hb (i : Fin q) : b i = r^i.val := by
    unfold b
    rw [Module.Basis.reindex_apply,(AdjoinRoot.powerBasis' hm).basis_eq_pow]
    rfl
  exact extend_weight hq a v hf ha r hr b hb

end DirectedSteiner.Fixed.Split
