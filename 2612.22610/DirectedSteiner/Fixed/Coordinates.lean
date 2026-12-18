import DirectedSteiner.Fixed.Ramified
import DirectedSteiner.Fixed.Split
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.Localization.Away.Basic

/-! The coordinate rings of the split affine charts of the Garcia–Stichtenoth tower. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset Polynomial
open scoped Classical WithZero

structure Chart (K A : Type) [Field K] [CommRing A] [Algebra K A] (q d : ℕ) where
  x : Fin (d+1) → A
  v : Valuation A ℤᵐ⁰
  faithful : ∀ y, v y = 0 → y = 0
  infinity : ∀ i, v (x i) = WithZero.exp ((q^(d-i.val) : ℕ) : ℤ)
  traceUnit : ∀ i, IsUnit ((x i)^q + x i)
  step : ∀ i : Fin d, ((x i.succ)^q + x i.succ) * ((x i.castSucc)^q + x i.castSucc)
    = (x i.castSucc)^(q+1)
  ev : paths q K d → A →ₐ[K] K
  coord : ∀ p i, ev p (x i) = p.val i

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {q d : ℕ}

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

private theorem parameter_value {x a : A} (v : Valuation A ℤᵐ⁰) (hq : 2 ≤ q)
    (hx : v x = WithZero.exp 1) (ha : a * (x^q + x) = x^(q+1)) :
    v a = WithZero.exp 1 := by
  have hv : v x < v (x^q) := by
    rw [map_pow,hx,← WithZero.exp_nsmul,nsmul_eq_mul,mul_one]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have he := congrArg v ha
  rw [map_mul,v.map_add_eq_of_lt_left hv,map_pow,map_pow,pow_succ',hx] at he
  exact mul_right_cancel₀ (pow_ne_zero _ WithZero.exp_pos.ne') he

private theorem parameter_eval (C : Chart K A q d) (hq : 2 ≤ q) (p : paths q K d)
    (a : A) (ha : a * ((C.x (Fin.last d))^q + C.x (Fin.last d)) = (C.x (Fin.last d))^(q+1)) :
    C.ev p a = nextValue q (p.val (Fin.last d)) := by
  have h := congrArg (C.ev p) ha
  rw [map_mul,map_add,map_pow,map_pow,C.coord] at h
  have ht := p.property.1 (Fin.last d)
  have hn : p.val (Fin.last d) ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by omega : q ≠ 0),zero_add] at ht
    exact ht rfl
  rw [nextValue,← mul_div_mul_right _ _ hn,add_one_mul,← pow_succ,← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ q)]
  exact (eq_div_iff ht).mpr h

theorem initial_chart (K : Type) [Field K] (hq : 2 ≤ q) :
    let B := Localization.Away (X^q + X : K[X])
    IsDomain B ∧ ∃ C : Chart K B q 0, C.x 0 = algebraMap K[X] B X := by
  let f : K[X] := X^q + X
  let B := Localization.Away f
  let T := algebraMap K[X] B X
  have hf : f ≠ 0 :=
    (monic_X_pow_add (p := (X:K[X])) (n := q) (by
      rw [degree_X]
      exact_mod_cast (show 1 < q by omega))).ne_zero
  let hB := IsLocalization.Away.isDomain B hf
  have hi : IsUnit (algebraMap K[X] (RatFunc K) f) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hf
    exact RatFunc.algebraMap_injective K (h.trans (map_zero _).symm)
  let g : B →+* RatFunc K := IsLocalization.Away.lift f hi
  let v := (RatFunc.inftyValuation K).comap g
  have htrace : IsUnit (algebraMap K[X] B f) := IsLocalization.Away.algebraMap_isUnit f
  have hv (y : B) (hy : v y = 0) : y = 0 := by
    have hg : g y = 0 := (RatFunc.inftyValuation K).zero_iff.mp hy
    obtain ⟨n,P,hP⟩ := IsLocalization.Away.surj f y
    have hh := congrArg g hP
    rw [map_mul,hg,zero_mul,IsLocalization.Away.lift_eq] at hh
    have hc : P = 0 := RatFunc.algebraMap_injective K (hh.symm.trans (map_zero _).symm)
    rw [hc,map_zero] at hP
    exact (mul_eq_zero.mp hP).resolve_right (htrace.pow n).ne_zero
  have hval : v T = WithZero.exp 1 := by
    unfold v g T
    rw [Valuation.comap_apply,IsLocalization.Away.lift_eq,RatFunc.algebraMap_X,
      RatFunc.inftyValuation.X]
  have ht : IsUnit (T^q+T) := by
    simpa only [f,T,map_pow,map_add] using htrace
  have hp (p : paths q K 0) : IsUnit (aeval (p.val 0) f) := by
    apply isUnit_iff_ne_zero.mpr
    simpa only [f,map_add,map_pow,aeval_X] using p.property.1 0
  let ev (p : paths q K 0) : B →ₐ[K] K := IsLocalization.Away.liftAlgHom f (hp p)
  have hc (p : paths q K 0) (i : Fin (0+1)) : ev p T = p.val i := by
    unfold ev T
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,
      show i = 0 by omega]
  exact ⟨hB,⟨fun _ => T,v,hv,fun i => by simpa only [Nat.zero_sub,pow_zero,
    Nat.cast_one] using hval,fun _ => ht,fun i => Fin.elim0 i,ev,hc⟩,rfl⟩

theorem next_chart [IsDomain A] (C : Chart K A q d) (hq : 2 ≤ q) (a : A)
    (ha : a * ((C.x (Fin.last d))^q + C.x (Fin.last d)) = (C.x (Fin.last d))^(q+1)) :
    let B := AdjoinRoot (relation q a)
    IsDomain B ∧ ∃ D : Chart K B q (d+1),
      (∀ i : Fin (d+1), D.x i.castSucc = algebraMap A B (C.x i)) ∧
      D.x (Fin.last (d+1)) = AdjoinRoot.root (relation q a) ∧
      ∀ y, D.v (algebraMap A B y) = (C.v y)^q := by
  let B := AdjoinRoot (relation q a)
  let f := algebraMap A B
  let r := AdjoinRoot.root (relation q a)
  let x := Fin.snoc (α := fun _ => B) (fun i => f (C.x i)) r
  have hxc (i : Fin (d+1)) : x i.castSucc = f (C.x i) := Fin.snoc_castSucc ..
  have hxl : x (Fin.last (d+1)) = r := Fin.snoc_last ..
  have hlast : C.v (C.x (Fin.last d)) = WithZero.exp 1 := by
    simpa using C.infinity (Fin.last d)
  obtain ⟨hB,w,hw,hf,hr⟩ := ramified hq a C.v C.faithful
    (parameter_value C.v hq hlast ha)
  have hval (i : Fin (d+1+1)) : w (x i) = WithZero.exp ((q^(d+1-i.val) : ℕ) : ℤ) := by
    induction i using Fin.lastCases with
    | last => simpa only [hxl,Fin.val_last,Nat.sub_self,pow_zero,Nat.cast_one,r] using hr
    | cast j =>
      rw [hxc,show w (f (C.x j)) = _ from hf _,C.infinity,← WithZero.exp_nsmul,
        nsmul_eq_mul,Fin.val_castSucc,show d+1-j.val = d-j.val+1 by omega,
        pow_succ',Nat.cast_mul]
  have he : r^q+r = f a := by
    have h := AdjoinRoot.eval₂_root (relation q a)
    change Polynomial.eval₂ f r (X^q + X - Polynomial.C a) = 0 at h
    rw [eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at h
    exact sub_eq_zero.mp h
  have hu : IsUnit a := by
    apply isUnit_of_mul_isUnit_left (y := (C.x (Fin.last d))^q + C.x (Fin.last d))
    rw [ha]
    apply IsUnit.pow
    exact isUnit_of_dvd_unit (dvd_add (dvd_pow_self _ (by omega : q ≠ 0)) (dvd_refl _))
      (C.traceUnit _)
  have ht (i : Fin (d+1+1)) : IsUnit ((x i)^q + x i) := by
    induction i using Fin.lastCases with
    | last => rw [hxl,he]; exact hu.map f
    | cast j => rw [hxc,← map_pow,← map_add]; exact (C.traceUnit j).map f
  have hstep (i : Fin (d+1)) : ((x i.succ)^q + x i.succ) * ((x i.castSucc)^q + x i.castSucc)
      = (x i.castSucc)^(q+1) := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,hxl,hxc,he,← map_pow,← map_add,← map_mul,ha,map_pow]
    | cast j =>
      rw [Fin.succ_castSucc,hxc,hxc,← map_pow,← map_pow,← map_add,← map_add,← map_mul,
        C.step,map_pow]
  let initial (p : paths q K (d+1)) : paths q K d :=
    ⟨fun i => p.val i.castSucc,fun i => p.property.1 i.castSucc,fun i => by
      simpa only [Fin.succ_castSucc] using p.property.2 i.castSucc⟩
  have hp (p : paths q K (d+1)) :
      Polynomial.eval₂ (C.ev (initial p)).toRingHom (p.val (Fin.last (d+1))) (relation q a) = 0 := by
    rw [relation,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C]
    apply sub_eq_zero.mpr
    change _ = C.ev (initial p) a
    rw [parameter_eval C hq _ a ha]
    simpa only [Fin.succ_last] using p.property.2 (Fin.last d)
  let ev (p : paths q K (d+1)) : B →ₐ[K] K :=
    AdjoinRoot.liftAlgHom (relation q a) (C.ev (initial p)) (p.val (Fin.last (d+1))) (hp p)
  have hc (p : paths q K (d+1)) (i : Fin (d+1+1)) : ev p (x i) = p.val i := by
    induction i using Fin.lastCases with
    | last => rw [hxl]; exact AdjoinRoot.liftAlgHom_root ..
    | cast j =>
      rw [hxc]
      exact (AdjoinRoot.liftAlgHom_of _ _ _ (hp p) (C.x j)).trans (C.coord (initial p) j)
  exact ⟨hB,⟨x,w,hw,hval,ht,hstep,ev,hc⟩,hxc,hxl,hf⟩

theorem charts (K : Type) [Field K] (hq : 2 ≤ q) (d : ℕ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A), IsDomain A ∧ Nonempty (Chart K A q d) := by
  induction d with
  | zero =>
    obtain ⟨h,C,_⟩ := initial_chart K hq
    exact ⟨_,_,_,h,⟨C⟩⟩
  | succ d ih =>
    obtain ⟨A,_,_,_,⟨C⟩⟩ := ih
    obtain ⟨b,hb⟩ := (C.traceUnit (Fin.last d)).exists_right_inv
    let a := (C.x (Fin.last d))^(q+1) * b
    have ha : a * ((C.x (Fin.last d))^q + C.x (Fin.last d)) = (C.x (Fin.last d))^(q+1) := by
      unfold a
      rw [mul_assoc,mul_comm b,hb,mul_one]
    obtain ⟨h,D,_⟩ := next_chart C hq a ha
    exact ⟨_,_,_,h,⟨D⟩⟩

end DirectedSteiner.Fixed.Split
