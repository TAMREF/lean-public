import DirectedSteiner.Fixed.Levels
import DirectedSteiner.Fixed.NextDimension
import DirectedSteiner.Fixed.NoNegative
import DirectedSteiner.Fixed.NextRegular
import DirectedSteiner.Fixed.Birth

/-! A full extension step with all branch conditions and the dimension estimate. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical WithZero
variable {K : Type} [Field K] [Fintype K] {q d : ℕ}
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem trace_weight {A : Type} [CommRing A] [Algebra K A] (hq : 2 ≤ q)
    (L : Level K A q d (genusAt q d)) :
    L.C.v (traceBase L.C) = WithZero.exp ((q^(d+1) : ℕ) : ℤ) := by
  have hx : L.C.v (L.C.x 0) = WithZero.exp ((q^d : ℕ) : ℤ) := by
    simpa only [Fin.val_zero,Nat.sub_zero] using L.C.infinity 0
  have hp : L.C.v (L.C.x 0 ^ q) = WithZero.exp ((q^(d+1) : ℕ) : ℤ) := by
    rw [map_pow,hx,← WithZero.exp_nsmul,nsmul_eq_mul,pow_succ',Nat.cast_mul]
  have hlt : L.C.v (L.C.x 0) < L.C.v (L.C.x 0 ^ q) := by
    rw [hx,hp,WithZero.exp_lt_exp]
    exact_mod_cast Nat.pow_lt_pow_right (show 1 < q by omega) (Nat.lt_succ_self d)
  rw [traceBase,L.C.v.map_add_eq_of_lt_left hlt,hp]

private theorem zero_size {A : Type} [CommRing A] [Algebra K A] (hq : 2 ≤ q)
    (L : Level K A q d (genusAt q d)) :
    residues (regularAt L.φ) (traceBase L.C) 1 := by
  obtain ⟨_,h,_⟩ := zero_residue L.φ (traceBase L.C) (L.C.traceUnit _) hq L.trace
  refine ⟨fun _ => 1,fun x hx => ?_⟩
  obtain ⟨c,y,hy,he⟩ := h x hx
  exact ⟨fun _ => c,y,hy,by simpa only [Fintype.sum_unique,Algebra.smul_def,mul_one] using he⟩

private theorem next_bounds {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (hq : 2 ≤ q) (L : Level K A q d (genusAt q d)) (D : Chart K B q (d+1))
    (hmap : ∀ x, D.v (algebraMap A B x) = (L.C.v x)^q)
    (hr : RationalInfinity K D.v) (r : B) (hy : D.v r = WithZero.exp 1)
    (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = r^i.val)
    (s c : L.I → A) (hs : ∀ i, s i ∈ L.U i)
    (hc : ∀ i, residues (L.U i) (s i) (branchCost q d (L.k i))) (W : Subalgebra K B)
    (hw : ∀ z, z ∈ W ↔ integralBlock q (regularAt L.φ) 1 r z ∧
      ∀ i, integralBlock q (L.U i) (s i) (r-algebraMap A B (c i)) z) :
    (∀ z ∈ W, z ≠ 0 → 1 ≤ D.v z) ∧
    ∀ u, u+1 ≤ Module.finrank K (ball W D.v (bounded_constants D.v) u) + genusAt q (d+1) := by
  let U (j : Option L.I) := j.elim (regularAt L.φ) L.U
  let S (j : Option L.I) := j.elim 1 s
  let C (j : Option L.I) := j.elim 0 c
  let τ (j : Option L.I) := j.elim 1 (fun i => q^(d-L.k i))
  let ρ (j : Option L.I) := j.elim 0 (fun i => branchCost q d (L.k i))
  have hP (x : A) : x ∈ L.P ↔ ∀ j, x ∈ U j := by
    rw [L.regular]
    exact ⟨fun h j => by cases j with
      | none => exact h.1
      | some i => exact h.2 i,fun h => ⟨h none,fun i => h (some i)⟩⟩
  have hW (z : B) :
      z ∈ W ↔ ∀ j, integralBlock q (U j) (S j) (r-algebraMap A B (C j)) z := by
    rw [hw]
    constructor
    · rintro ⟨h₁,h₂⟩ (_ | i)
      · simpa only [U,S,C,Option.elim_none,map_zero,sub_zero] using h₁
      · exact h₂ i
    · intro h
      exact ⟨by simpa only [U,S,C,Option.elim_none,map_zero,sub_zero] using h none,
        fun i => h (some i)⟩
  have hS (j : Option L.I) : S j ∈ U j := by
    cases j with
    | none => exact (regularAt L.φ).one_mem
    | some i => exact hs i
  have hτ (j : Option L.I) : residues (U j) (traceBase L.C) (τ j) := by
    cases j with
    | none => exact zero_size hq L
    | some i => exact (L.branch i).size
  have hρ (j : Option L.I) : residues (U j) (S j) (ρ j) := by
    cases j with
    | none => exact residues_unit (regularAt L.φ)
    | some i => exact hc i
  have hsum : ∑ j, τ j ≤ q^(d+1) := by
    rw [Fintype.sum_option]
    change 1 + ∑ i, q^(d-L.k i) ≤ _
    rw [L.weights (fun k => q^(d-k)),trace_budget hq d]
  have hcost : ∑ j, ρ j = (q-1)*∑ k ∈ range (d+1), branchCost q d k := by
    rw [Fintype.sum_option]
    exact (zero_add _).trans (L.weights (branchCost q d))
  have hn := no_negative hq L.C.v D.v U L.P W r S C L.C.faithful hmap hy hb hP hW hS L.positive
  obtain ⟨ht,hclear⟩ := L.clears hq
  have hdim := next_dimension hq L.C.v D.v U L.P W r S C (traceBase L.C) τ ρ
    (L.C.traceUnit _) (pow_pos (by omega) _) (trace_weight hq L) hmap hy hb hP hW ht hclear
    hS hτ hρ hsum (fun u => (ball_dimension L.P _ _ L.rational L.positive u).1)
    (fun u => (ball_dimension W _ _ hr hn u).1) L.lower
  rw [hcost] at hdim
  exact ⟨hn,by simpa only [genusAt] using hdim⟩

private theorem assemble {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (hq : 2 ≤ q) (hK : Fintype.card K = q^2) (L : Level K A q d (genusAt q d))
    (D : Chart K B q (d+1)) (a : B) (ha : parameterAt D a)
    (hD : ∀ i : Fin (d+1), D.x i.castSucc = algebraMap A B (L.C.x i))
    (hmap : ∀ x, D.v (algebraMap A B x) = (L.C.v x)^q)
    (hr : RationalInfinity K D.v) (hpow : ∀ x y : B, (x+y)^q = x^q+y^q)
    (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = (D.x (Fin.last (d+1)))^i.val)
    (ψ : K → B →ₐ[K] SeriesField K) (z : SeriesField K)
    (hψ : ∀ c : K, c^q+c = 0 →
      (∀ x, ψ c (algebraMap A B x) = L.φ x) ∧
      ψ c (D.x (Fin.last (d+1))) = z + algebraMap K (SeriesField K) c ∧
      hasValue (ψ c) (D.x (Fin.last (d+1))) c)
    (s c : L.I → A) (V : L.I → Subalgebra K B)
    (hs : ∀ i, s i ∈ L.U i)
    (hc : ∀ i, residues (L.U i) (s i) (branchCost q d (L.k i)))
    (hV : ∀ i y, y ∈ V i ↔ integralBlock q (L.U i) (s i)
      (D.x (Fin.last (d+1))-algebraMap A B (c i)) y)
    (hbranch : ∀ i, Branch D a (L.k i) (V i)) :
    Nonempty (Level K B q (d+1) (genusAt q (d+1))) := by
  let r := D.x (Fin.last (d+1))
  have hzero : (0 : K)^q+0 = 0 := by rw [zero_pow (by omega : q ≠ 0),zero_add]
  have htrace (u : K) (hu : u^q+u = 0) :
      ψ u (traceBase D) = (seriesX K)^q + seriesX K := by
    have h := hD 0
    rw [Fin.castSucc_zero] at h
    rw [traceBase,h,← map_pow,← map_add,(hψ u hu).1]
    exact L.trace
  have horig (u : K) (hu : u^q+u = 0) (i : Fin (d+1)) :
      hasValue (ψ u) (D.x i.castSucc) 0 := by
    unfold hasValue
    rw [hD,(hψ u hu).1]
    exact L.origin i
  have h0 (i : Fin (d+1+1)) : hasValue (ψ 0) (D.x i) 0 := by
    induction i using Fin.lastCases with
    | last => exact (hψ 0 hzero).2.2
    | cast i => exact horig 0 hzero i
  let I := L.I ⊕ Offshoot K q
  let k : I → ℕ := Sum.elim L.k (fun _ => d+1)
  let U : I → Subalgebra K B := Sum.elim V (fun u => regularAt (ψ u.val))
  have hbefore (i : I) : k i ≤ d+1 := by
    cases i with
    | inl j => exact (L.before j).trans (Nat.le_succ _)
    | inr _ => exact le_rfl
  have hweights (f : ℕ → ℕ) : ∑ i, f (k i) = (q-1) * ∑ j ∈ range (d+1+1), f j := by
    rw [Fintype.sum_sum_type]
    change (∑ i, f (L.k i)) + (∑ _ : Offshoot K q, f (d+1)) = _
    rw [L.weights,Finset.sum_const,card_univ,offshoot_count hq hK,smul_eq_mul,
      sum_range_succ _ (d+1),mul_add]
  have hbranches (i : I) : Branch D a (k i) (U i) := by
    cases i with
    | inl j => exact hbranch j
    | inr u =>
      exact branch_birth hq hpow D a ha (ψ u.val) (htrace u.val u.property.2)
        u.val u.property.1 u.property.2 (Hermitian.norm_fixed hK u.val)
        (hψ u.val u.property.2).2.2 (horig _ u.property.2)
  let W : Subalgebra K B := {
    carrier := {x | x ∈ regularAt (ψ 0) ∧ ∀ i, x ∈ U i}
    zero_mem' := ⟨(regularAt (ψ 0)).zero_mem,fun i => (U i).zero_mem⟩
    one_mem' := ⟨(regularAt (ψ 0)).one_mem,fun i => (U i).one_mem⟩
    add_mem' := fun hx hy => ⟨(regularAt (ψ 0)).add_mem hx.1 hy.1,
      fun i => (U i).add_mem (hx.2 i) (hy.2 i)⟩
    mul_mem' := fun hx hy => ⟨(regularAt (ψ 0)).mul_mem hx.1 hy.1,
      fun i => (U i).mul_mem (hx.2 i) (hy.2 i)⟩
    algebraMap_mem' := fun x => ⟨(regularAt (ψ 0)).algebraMap_mem x,fun i => (U i).algebraMap_mem x⟩ }
  have hreg (x : B) : x ∈ W ↔ x ∈ regularAt (ψ 0) ∧ ∀ i, x ∈ U i := Iff.rfl
  have hw (x : B) : x ∈ W ↔ integralBlock q (regularAt L.φ) 1 r x ∧
      ∀ i, integralBlock q (L.U i) (s i) (r-algebraMap A B (c i)) x := by
    rw [hreg,← next_regular hq hK L.φ r hb ψ z hψ x]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨fun u hu => ?_,fun i => (hV i x).mp (h' (.inl i))⟩
      by_cases hne : u = 0
      · subst u; exact h
      · exact h' (.inr ⟨u,hne,hu⟩)
    · rintro ⟨h,h'⟩
      refine ⟨h 0 hzero,?_⟩
      intro i
      cases i with
      | inl j => exact (hV j x).mpr (h' j)
      | inr u => exact h u.val u.property.2
  have hy : D.v r = WithZero.exp 1 := by simpa [r] using D.infinity (Fin.last (d+1))
  obtain ⟨hn,hl⟩ := next_bounds hq L D hmap hr r hy hb s c hs hc W hw
  exact ⟨D,a,ha,ψ 0,htrace 0 hzero,h0,I,inferInstance,k,hbefore,hweights,U,hbranches,
    W,hreg,hr,hn,hl⟩

theorem successor_level (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    (L : HasLevel K q d (genusAt q d)) : HasLevel K q (d+1) (genusAt q (d+1)) := by
  obtain ⟨A,_,_,_,⟨L⟩⟩ := L
  let B := AdjoinRoot (relation q L.a)
  obtain ⟨hB,D,hD,hlast,hmap⟩ := next_chart L.C hq L.a L.param
  refine ⟨B,inferInstance,inferInstance,hB,?_⟩
  obtain ⟨p,e,hp,hprime,_,he⟩ := split_parameters hq hK
  let : Fact p.Prime := ⟨hprime⟩
  let : CharP B p := (Algebra.charP_iff K B p).mp hp
  have hpow (x y : B) : (x+y)^q = x^q+y^q := by
    simpa only [← he] using add_pow_char_pow x y p e
  have hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = (D.x (Fin.last (d+1)))^i.val := by
    rw [hlast]
    simpa only [map_zero,sub_zero] using shifted_basis hq L.a 0
  have hr := next_infinity hq L.C L.rational L.a D hlast hmap
  have hz := zero_parameter L.φ _ L.a hq (L.origin (Fin.last d))
    (coord_unit L.C hq _) L.param
  obtain ⟨ψ,z,hψ⟩ := zero_lifts hq he L.φ L.a hz
  obtain ⟨a,ha⟩ := choose_parameter D
  choose s c V hs hc hv hbranch using fun i => next_branch hq (L.before i) L.C L.a (L.U i)
    (L.branch i) hB hpow D hD hlast a ha
  apply assemble hq hK L D a ha hD hmap hr hpow hb ψ z _ s c V hs hc hv hbranch
  rw [hlast]
  exact hψ

end DirectedSteiner.Fixed.Split
