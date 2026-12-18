import DirectedSteiner.Fixed.PoleStep

/-! The finite branches grouped by the first nonzero trace-zero coordinate. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {d q k : ℕ}

def branchCost (q d k : ℕ) := if 2*k ≤ d then q^k else 0

def traceBase (C : Chart K A q d) := (C.x 0)^q + C.x 0

def parameterAt (C : Chart K A q d) (a : A) : Prop :=
  a * ((C.x (Fin.last d))^q + C.x (Fin.last d)) = (C.x (Fin.last d))^(q+1)

structure Branch (C : Chart K A q d) (a : A) (k : ℕ) (U : Subalgebra K A) : Prop where
  trace : traceBase C ∈ U
  clears : ∀ x, ∃ n : ℕ, (traceBase C)^n * x ∈ U
  size : residues U (traceBase C) (q^(d-k))
  simple : 2*k ≤ d → ∃ s ∈ U, IsUnit s ∧ residues U s (q^k) ∧ orderUnit U (s*a)
  pending : d < 2*k → ∃ i : Fin (d+1), i.val+d+1 = 2*k ∧
    (∀ j : Fin (d+1), j.val ≤ i.val → smallAt q U (C.x j)) ∧
    ∃ β ∈ U, β^q = β ∧ ∃ b : A, C.x i*b = 1 ∧ orderUnit U ((C.x i)^q*a) ∧
      a - ((β*b)^q+β*b) ∈ U

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

private theorem block_monomial {B : Type} [CommRing B] [Algebra K B] [Algebra A B]
    {U : Subalgebra K A} {s : A} {W : Subalgebra K B} {r : B}
    (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z) (i : ℕ) (hi : i < q)
    {c : A} (hc : c ∈ U) : algebraMap A B (twist s i * c) * r^i ∈ W := by
  let j : Fin q := ⟨i,hi⟩
  apply (hw _).mpr
  refine ⟨fun k => if k = j then c else 0,fun k => by dsimp only; split; exact hc; exact U.zero_mem,?_⟩
  rw [Fintype.sum_eq_single j]
  · simp [j]
  · intro k hk; simp [hk]

private theorem block_contains {B : Type} [CommRing B] [Algebra K B] [Algebra A B]
    (hq : 2 ≤ q) {U : Subalgebra K A} {s : A} {W : Subalgebra K B} {r : B}
    (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z) :
    ∀ x ∈ U, algebraMap A B x ∈ W := by
  intro x hx
  simpa only [twist,ite_true,one_mul,pow_zero,mul_one] using
    block_monomial hw 0 (by omega) hx

private theorem map_orderUnit {B : Type} [CommRing B] [Algebra K B] [Algebra A B]
    {U : Subalgebra K A} {W : Subalgebra K B} (h : ∀ x ∈ U, algebraMap A B x ∈ W)
    {x : A} (hx : orderUnit U x) : orderUnit W (algebraMap A B x) := by
  obtain ⟨h₁,y,h₂,h₃⟩ := hx
  exact ⟨h _ h₁,algebraMap A B y,h _ h₂,by rw [← map_mul,h₃,map_one]⟩

private theorem block_clears {B : Type} [CommRing B] [Algebra K B] [Algebra A B]
    {U : Subalgebra K A} {s t : A} {W : Subalgebra K B} {r : B}
    (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z) (hs : IsUnit s)
    (ht : t ∈ U) (hc : ∀ x, ∃ n : ℕ, t^n*x ∈ U)
    (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = r^i.val) (x : B) :
    ∃ n : ℕ, (algebraMap A B t)^n*x ∈ W := by
  obtain ⟨b,hb⟩ := hb
  have hi (i : Fin q) : IsUnit (twist s i.val) := by
    unfold twist
    split
    · exact isUnit_one
    · exact hs
  choose u hu using fun i => (hi i).exists_right_inv
  choose n hn using fun i => hc (u i*b.repr x i)
  let N := univ.sup n
  refine ⟨N,(hw _).mpr ⟨fun i => t^N*(u i*b.repr x i),?_,?_⟩⟩
  · intro i
    dsimp only
    have hN : n i ≤ N := Finset.le_sup (mem_univ i)
    rw [← Nat.sub_add_cancel hN,pow_add,mul_assoc]
    exact U.mul_mem (U.pow_mem ht _) (hn i)
  · have hx := b.sum_repr x
    simp only [hb,Algebra.smul_def] at hx
    calc
      _ = (algebraMap A B t)^N *
          ∑ i, algebraMap A B (b.repr x i) * r^i.val := by rw [hx]
      _ = _ := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_left_comm (twist s i.val),← mul_assoc (twist s i.val),hu,one_mul,
          map_mul,map_pow,mul_assoc]

private theorem lift_initial {B : Type} [CommRing B] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] (hq : 2 ≤ q) (hk : k ≤ d)
    {C : Chart K A q d} {a : A} {U : Subalgebra K A} (hu : Branch C a k U)
    {D : Chart K B q (d+1)} (hD : ∀ i : Fin (d+1), D.x i.castSucc = algebraMap A B (C.x i))
    {s : A} {W : Subalgebra K B} {r : B}
    (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z) (hs : IsUnit s)
    (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = r^i.val) :
    traceBase D ∈ W ∧ (∀ x, ∃ n : ℕ, (traceBase D)^n*x ∈ W) ∧
      residues W (traceBase D) (q^(d+1-k)) := by
  have ht : traceBase D = algebraMap A B (traceBase C) := by
    have h := hD 0
    rw [Fin.castSucc_zero] at h
    rw [traceBase,traceBase,h,map_add,map_pow]
  rw [ht,show d+1-k = d-k+1 by omega,pow_succ']
  exact ⟨block_contains hq hw _ hu.trace,block_clears hw hs hu.trace hu.clears hb,
    residues_lift hu.size hw⟩

private theorem ramification_start {U : Subalgebra K A} {C : Chart K A q d} (hq : 2 ≤ q)
    (hx : smallAt q U (C.x 0)) (ht : residues U (traceBase C) k) :
    residues U (C.x 0) k := by
  obtain ⟨v,hv⟩ := ht
  refine ⟨v,fun x h => ?_⟩
  obtain ⟨c,y,hy,he⟩ := hv x h
  refine ⟨c,((C.x 0)^(q-1)+1)*y,U.mul_mem hx.2.1 hy,?_⟩
  rw [he,traceBase,← mul_assoc,mul_add,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q),mul_one]

theorem coord_unit (C : Chart K A q d) (hq : 2 ≤ q) (i : Fin (d+1)) : IsUnit (C.x i) := by
  exact isUnit_of_dvd_unit (dvd_add (dvd_pow_self _ (by omega : q ≠ 0)) (dvd_refl _))
    (C.traceUnit i)

theorem choose_parameter (C : Chart K A q d) : ∃ a, parameterAt C a := by
  obtain ⟨b,hb⟩ := (C.traceUnit (Fin.last d)).exists_left_inv
  exact ⟨(C.x (Fin.last d))^(q+1)*b,by unfold parameterAt; rw [mul_assoc,hb,mul_one]⟩

theorem next_branch [IsDomain A] (hq : 2 ≤ q) (hk : k ≤ d)
    (C : Chart K A q d) (a : A) (U : Subalgebra K A) (hu : Branch C a k U) :
    let B := AdjoinRoot (relation q a)
    IsDomain B → (∀ x y : B, (x+y)^q = x^q + y^q) →
    ∀ (D : Chart K B q (d+1)), (∀ i : Fin (d+1), D.x i.castSucc = algebraMap A B (C.x i)) →
      D.x (Fin.last (d+1)) = AdjoinRoot.root (relation q a) →
    ∀ a' : B, parameterAt D a' →
      ∃ (s c : A) (W : Subalgebra K B), s ∈ U ∧ residues U s (branchCost q d k) ∧
        (∀ z, z ∈ W ↔ integralBlock q U s (D.x (Fin.last (d+1))-algebraMap A B c) z) ∧
        Branch D a' k W := by
  intro B hB hpow D hD hlast a' ha'
  let y := D.x (Fin.last (d+1))
  have hr : y^q+y = algebraMap A B a := by
    have h := AdjoinRoot.eval₂_root (relation q a)
    change Polynomial.eval₂ (algebraMap A B) (AdjoinRoot.root (relation q a))
      (Polynomial.X^q + Polynomial.X - Polynomial.C a) = 0 at h
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h
    unfold y
    rw [hlast]
    exact sub_eq_zero.mp h
  have hb (c : A) : ∃ b : Module.Basis (Fin q) A B,
      ∀ i, b i = (y-algebraMap A B c)^i.val := by
    unfold y
    rw [hlast]
    exact shifted_basis hq a c
  by_cases hsimple : 2*k ≤ d
  · obtain ⟨s,hs,hsu,hres,hsa⟩ := hu.simple hsimple
    have hrel : ∃ u ∈ U, algebraMap A B s * (y^q+y) = algebraMap A B u :=
      ⟨s*a,hsa.1,by rw [hr,map_mul]⟩
    obtain ⟨W,hw⟩ := integral_order hq U s hs y hrel
    have hw' : ∀ z, z ∈ W ↔ integralBlock q U s (y-algebraMap A B 0) z := by
      simpa only [map_zero,sub_zero] using hw
    obtain ⟨ht,htc,htr⟩ := lift_initial hq hk hu hD hw' hsu (hb 0)
    refine ⟨s,0,W,hs,?_,hw',ht,htc,htr,?_,fun h => by omega⟩
    · simpa only [branchCost,ite_eq_left hsimple] using hres
    intro _
    obtain ⟨b,hby⟩ := (coord_unit D hq (Fin.last (d+1))).exists_right_inv
    have hmem := block_contains hq hw
    have hmul (j : ℕ) (hj : 0 < j) (hj' : j < q) :
        algebraMap A B s * y^j ∈ W := by
      simpa only [twist,ite_eq_right hj.ne',mul_one] using
        block_monomial hw j hj' U.one_mem
    have hunit : orderUnit W (algebraMap A B s*(y^q+y)) := by
      rw [hr,← map_mul]
      exact map_orderUnit hmem hsa
    obtain ⟨hbm,hbu⟩ := simple_pole hq W y (algebraMap A B s) b a' (hmem _ hs)
      (by simpa only [pow_one] using hmul 1 (by decide) hq)
      (hmul _ (by omega) (by omega)) hunit hby ha'
    exact ⟨b,hbm,IsUnit.of_mul_eq_one_right _ hby,
      residues_ramified hq hby hs hres hw hrel,hbu⟩
  obtain ⟨i,hi,hsmall,β,hβ,hfix,b,hbi,hunit,he⟩ := hu.pending (by omega)
  let c := β*b
  let r := y - algebraMap A B c
  have hrel : ∃ u ∈ U, algebraMap A B 1 * (r^q+r) = algebraMap A B u := by
    refine ⟨a-(c^q+c),he,?_⟩
    rw [map_one,one_mul,map_sub,map_add,map_pow,← hr,eq_sub_iff_add_eq,← add_add_add_comm,
      ← hpow]
    simp only [r,sub_add_cancel]
  obtain ⟨W,hw⟩ := integral_order hq U 1 U.one_mem r hrel
  obtain ⟨ht,htc,htr⟩ := lift_initial hq hk hu hD hw isUnit_one (hb c)
  have hmem := block_contains hq hw
  have hm (j : Fin (d+1)) (hj : j.val ≤ i.val) : smallAt q W (D.x j.castSucc) := by
    rw [hD]
    obtain ⟨h₁,h₂⟩ := hsmall j hj
    refine ⟨hmem _ h₁,?_⟩
    simpa only [map_add,map_pow,map_one] using map_orderUnit hmem h₂
  have hmi : D.x i.castSucc * algebraMap A B b = 1 := by
    rw [hD,← map_mul,hbi,map_one]
  have hshift : r ∈ W := by
    simpa [twist] using
      block_monomial hw 1 hq U.one_mem
  have hmul : D.x i.castSucc * y ∈ W := by
    have heq : D.x i.castSucc * y = D.x i.castSucc * r + algebraMap A B β := by
      unfold r c
      rw [map_mul,mul_sub,mul_left_comm _ (algebraMap A B β),hmi,mul_one,sub_add_cancel]
    rw [heq]
    exact W.add_mem (W.mul_mem (hm i le_rfl).1 hshift) (hmem _ hβ)
  have hu' : orderUnit W ((D.x i.castSucc)^q*(y^q+y)) := by
    rw [hr,hD,← map_pow,← map_mul]
    exact map_orderUnit hmem hunit
  obtain ⟨ha,hd⟩ := emerge hq W y _ a' hmul (hm i le_rfl).1 hu' ha'
  refine ⟨1,c,W,U.one_mem,?_,hw,ht,htc,htr,?_,?_⟩
  · simpa only [branchCost,ite_eq_right hsimple] using residues_unit U
  · intro h
    have hi0 : i.castSucc = 0 := by ext; simp only [Fin.val_castSucc,Fin.val_zero]; omega
    rw [hi0] at ha
    have hs := hm i le_rfl
    rw [hi0] at hs
    rw [show d+1-k = k by omega] at htr
    exact ⟨D.x 0,hs.1,coord_unit D hq _,ramification_start hq hs htr,ha⟩
  · intro h
    let j : Fin (d+1) := ⟨i.val-1,by omega⟩
    have hj : j.val+1 = i.val := by unfold j; dsimp; omega
    have hs : j.succ = i.castSucc := Fin.ext hj
    obtain ⟨b',hb'⟩ := (coord_unit D hq j.castSucc).exists_right_inv
    have ht' := D.step j
    rw [hs] at ht'
    have hfix' : (algebraMap A B β)^q = algebraMap A B β := by rw [← map_pow,hfix]
    have hd' : a' - algebraMap A B β * algebraMap A B b ∈ W := by
      have hsum := W.add_mem hd hshift
      unfold r c at hsum
      rwa [map_mul,sub_add_sub_cancel] at hsum
    refine ⟨j.castSucc,by rw [Fin.val_castSucc]; omega,?_,
      algebraMap A B β,hmem _ hβ,hfix',b',hb',?_⟩
    · intro l hl
      rw [Fin.val_castSucc] at hl
      let l' : Fin (d+1) := ⟨l.val,by omega⟩
      rw [show l = l'.castSucc from Fin.ext rfl]
      exact hm l' (by change l.val ≤ i.val; omega)
    · exact descend_offset hq W _ _ b' _ _ _ (hm i le_rfl) (hm j (by omega)) (hmem _ hβ)
        hfix' hb' hmi ht' ha hd'

end DirectedSteiner.Fixed.Split
