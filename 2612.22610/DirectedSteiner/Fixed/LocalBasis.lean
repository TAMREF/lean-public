import DirectedSteiner.Fixed.Coordinates

/-! Local orders in an additive extension. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset Polynomial
open scoped Classical

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] {q : ℕ}

def twist (s : A) (i : ℕ) := if i = 0 then 1 else s

def integralBlock (q : ℕ) (U : Subalgebra K A) (s : A) (r z : B) : Prop :=
  ∃ c : Fin q → A, (∀ i, c i ∈ U) ∧
    z = ∑ i, algebraMap A B (twist s i.val * c i) * r^i.val

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

omit [Algebra K B] [IsScalarTower K A B] in
private theorem block_add {U : Subalgebra K A} {s : A} {r x y : B}
    (hx : integralBlock q U s r x) (hy : integralBlock q U s r y) :
    integralBlock q U s r (x+y) := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  exact ⟨fun i => c i + d i,fun i => U.add_mem (hc i) (hd i),by
    simp only [mul_add,map_add,add_mul,sum_add_distrib]⟩

omit [Algebra K B] [IsScalarTower K A B] in
private theorem block_sum {U : Subalgebra K A} {s : A} {r : B}
    (f : Fin q → B) (h : ∀ i, integralBlock q U s r (f i)) :
    integralBlock q U s r (∑ i, f i) := by
  induction (univ : Finset (Fin q)) using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => U.zero_mem,by simp⟩
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact block_add (h i) ih

omit [Algebra K B] [IsScalarTower K A B] in
private theorem block_term {U : Subalgebra K A} (s : A) (r : B) (i : ℕ)
    (hi : i < q) {c : A} (hc : c ∈ U) :
    integralBlock q U s r (algebraMap A B (twist s i * c) * r^i) := by
  let j : Fin q := ⟨i,hi⟩
  refine ⟨fun k => if k = j then c else 0,fun k => by dsimp only; split; exact hc; exact U.zero_mem,?_⟩
  rw [Fintype.sum_eq_single j]
  · simp [j]
  · intro k hk; simp [hk]

omit [Algebra K B] [IsScalarTower K A B] in
private theorem block_regular {U : Subalgebra K A} {s : A} (hs : s ∈ U) (r : B) (i : ℕ)
    (hi : i < q) {c : A} (hc : c ∈ U) :
    integralBlock q U s r (algebraMap A B (s*c) * r^i) := by
  by_cases he : i = 0
  · subst i
    simpa only [twist,ite_true,one_mul] using block_term s r 0 hi (U.mul_mem hs hc)
  · simpa only [twist,ite_eq_right he] using block_term s r i hi hc

omit [Algebra K B] [IsScalarTower K A B] in
private theorem block_pair {U : Subalgebra K A} {s : A} (hs : s ∈ U)
    {r : B} (hr : ∃ a ∈ U, algebraMap A B s * (r^q+r) = algebraMap A B a)
    (i j : Fin q) {c d : A} (hc : c ∈ U) (hd : d ∈ U) :
    integralBlock q U s r ((algebraMap A B (twist s i.val * c) * r^i.val) *
      (algebraMap A B (twist s j.val * d) * r^j.val)) := by
  rw [mul_mul_mul_comm,← map_mul,← pow_add]
  by_cases hi : i.val = 0
  · rw [hi,zero_add,show twist s 0 = 1 by simp [twist],one_mul,mul_left_comm c]
    exact block_term s r _ j.isLt (U.mul_mem hc hd)
  by_cases hj : j.val = 0
  · rw [hj,add_zero,show twist s 0 = 1 by simp [twist],one_mul,mul_assoc]
    exact block_term s r _ i.isLt (U.mul_mem hc hd)
  simp only [twist,ite_eq_right hi,ite_eq_right hj]
  by_cases hsmall : i.val+j.val < q
  · rw [mul_assoc]
    exact block_regular hs r _ hsmall (U.mul_mem hc (U.mul_mem hs hd))
  obtain ⟨a,ha,he⟩ := hr
  let t := i.val+j.val-q
  have h : i.val+j.val = q+t := by unfold t; omega
  have heq : algebraMap A B (s*c*(s*d)) * r^(i.val+j.val) =
      algebraMap A B (s*(c*d*a))*r^t + algebraMap A B (s*(-(s*c*d)))*r^(t+1) := by
    rw [h,pow_add,pow_succ]
    simp only [map_mul,map_neg,← he]
    ring
  rw [heq]
  exact block_add (block_regular hs r _ (by omega) (U.mul_mem (U.mul_mem hc hd) ha))
    (block_regular hs r _ (by omega) (U.neg_mem (U.mul_mem (U.mul_mem hs hc) hd)))

theorem integral_order (hq : 2 ≤ q) (U : Subalgebra K A) (s : A) (hs : s ∈ U)
    (r : B) (hr : ∃ a ∈ U, algebraMap A B s * (r^q+r) = algebraMap A B a) :
    ∃ W : Subalgebra K B, ∀ z, z ∈ W ↔ integralBlock q U s r z := by
  have hbase (c : A) (hc : c ∈ U) : integralBlock q U s r (algebraMap A B c) := by
    simpa only [twist,ite_true,one_mul,pow_zero,mul_one] using
      block_term s r 0 (show 0 < q by omega) hc
  let W : Subalgebra K B := {
    carrier := {z | integralBlock q U s r z}
    add_mem' := fun hx hy => block_add hx hy
    zero_mem' := by simpa using hbase 0 U.zero_mem
    one_mem' := by simpa using hbase 1 U.one_mem
    algebraMap_mem' := fun c => by
      rw [IsScalarTower.algebraMap_apply K A B]
      exact hbase _ (U.algebraMap_mem c)
    mul_mem' := by
      rintro _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
      rw [Finset.sum_mul]
      apply block_sum
      intro i
      rw [Finset.mul_sum]
      exact block_sum _ (fun j => block_pair hs hr i j (hc i) (hd j)) }
  exact ⟨W,fun _ => Iff.rfl⟩

theorem shifted_basis [IsDomain A] (hq : 2 ≤ q) (a c : A) :
    ∃ b : Module.Basis (Fin q) A (AdjoinRoot (relation q a)),
      ∀ i, b i = (AdjoinRoot.root (relation q a) -
        algebraMap A (AdjoinRoot (relation q a)) c)^i.val := by
  let p := relation q a
  let r := AdjoinRoot.root p
  let y := r - algebraMap A (AdjoinRoot p) c
  let f (i : Fin q) := y^i.val
  have hm : p.Monic := by
    unfold p
    rw [relation,add_sub_assoc]
    apply monic_X_pow_add
    rw [degree_X_sub_C]
    exact_mod_cast (show 1 < q by omega)
  have hd : p.natDegree = q := by
    unfold p
    rw [relation,add_sub_assoc,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X_pow,natDegree_X_sub_C]
    omega
  have hi : LinearIndependent A f := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let P : A[X] := ∑ j, C (g j) * (X - C c)^j.val
    have hp : p ∣ P := by
      apply AdjoinRoot.mk_eq_zero.mp
      simp only [P,map_sum,map_mul,map_pow,map_sub,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
      simp only [f,y,r,Algebra.smul_def] at hg
      exact hg
    have hlow : P.natDegree ≤ q-1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add,natDegree_pow,natDegree_X_sub_C,mul_one]
      omega
    have hz : P = 0 := by
      by_contra hn
      have := natDegree_le_of_dvd hp hn
      omega
    have h := congrArg (fun z : A[X] => (z.comp (X+C c)).coeff i.val) hz
    simp only [P,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,sub_comp,X_comp,add_sub_cancel_right,
      zero_comp,coeff_zero,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_eq_val] at h
    simpa using h
  have hs : ⊤ ≤ Submodule.span A (Set.range f) := by
    rw [← (AdjoinRoot.powerBasis' hm).basis.span_eq]
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    rw [(AdjoinRoot.powerBasis' hm).basis_eq_pow]
    apply (PowerBasis.mem_span_pow (x := y) (d := q) (by omega)).mpr
    refine ⟨(X+C c)^i.val,?_,?_⟩
    · rw [natDegree_pow,natDegree_X_add_C,mul_one,← hd]
      exact i.isLt
    · rw [map_pow,map_add,aeval_C,aeval_X]
      unfold y
      rw [sub_add_cancel]
      rfl
  exact ⟨Module.Basis.mk hi hs,fun i => congrFun (Module.Basis.coe_mk hi hs) i⟩

end DirectedSteiner.Fixed.Split
