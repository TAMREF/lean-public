import DirectedSteiner.Fixed.Branches
import DirectedSteiner.Fixed.ZeroPath
import DirectedSteiner.Fixed.Ball

/-! The local orders, their multiplicities, and the space regular away from infinity. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical WithZero

abbrev Offshoot (K : Type) [Field K] (q : ℕ) := {c : K // c ≠ 0 ∧ c^q+c = 0}

structure Level (K A : Type) [Field K] [Fintype K] [CommRing A] [Algebra K A] (q d g : ℕ) where
  C : Chart K A q d
  a : A
  param : parameterAt C a
  φ : A →ₐ[K] SeriesField K
  trace : φ (traceBase C) = (seriesX K)^q + seriesX K
  origin : ∀ i, hasValue φ (C.x i) 0
  I : Type
  finite : Fintype I
  k : I → ℕ
  before : ∀ i, k i ≤ d
  weights : ∀ f : ℕ → ℕ, ∑ i, f (k i) = (q-1) * ∑ j ∈ range (d+1), f j
  U : I → Subalgebra K A
  branch : ∀ i, Branch C a (k i) (U i)
  P : Subalgebra K A
  regular : ∀ x, x ∈ P ↔ x ∈ regularAt φ ∧ ∀ i, x ∈ U i
  rational : RationalInfinity K C.v
  positive : ∀ x ∈ P, x ≠ 0 → 1 ≤ C.v x
  lower : ∀ u, u+1 ≤ Module.finrank K (ball P C.v (bounded_constants C.v) u) + g

attribute [instance] Level.finite

def HasLevel (K : Type) [Field K] [Fintype K] (q d g : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A), IsDomain A ∧ Nonempty (Level K A q d g)

def genusAt (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => q * genusAt q d + (q-1) * ((q-1) * ∑ k ∈ range (d+1), branchCost q d k)

variable {K A : Type} [Field K] [Fintype K] [CommRing A] [Algebra K A] {q d g : ℕ}

set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

private theorem char_info (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    ∃ p e : ℕ, CharP K p ∧ p.Prime ∧ 0 < e ∧ q = p^e := by
  obtain ⟨p,hp,n,hprime,hn⟩ := FiniteField.card' K
  have hd : q ∣ p^(n:ℕ) := by
    rw [← hn,hK]
    exact dvd_pow_self _ (by decide)
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hprime).mp hd
  refine ⟨p,e,hp,hprime,?_,he⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at he
  omega

private theorem geom (hq : 2 ≤ q) (n : ℕ) :
    1 + (q-1) * ∑ j ∈ range n, q^j = q^n := by
  have h := geom_sum_mul_add (q-1) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
  rw [add_comm,mul_comm (q-1)]
  exact h

private theorem branch_sum (hq : 2 ≤ q) (d : ℕ) :
    1 + (q-1) * ∑ k ∈ range (d+1), branchCost q d k = q^(d/2+1) := by
  have he : (range (d+1)).filter (fun k => 2*k ≤ d) = range (d/2+1) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  simp only [branchCost,← sum_filter,he]
  exact geom hq _

private theorem genus_formula (hq : 2 ≤ q) (d : ℕ) :
    genusAt q d + q^(d/2+1) + q^((d+1)/2) = q^(d+1)+1 := by
  induction d with
  | zero => simp [genusAt]
  | succ d ih =>
    rw [genusAt,show (d+1+1)/2 = d/2+1 by omega,
      pow_succ' q ((d+1)/2),pow_succ' q (d+1)]
    have hq' : q-1+1 = q := Nat.sub_add_cancel (by omega)
    have hh := branch_sum hq d
    nlinarith only [congrArg (q * ·) ih,congrArg ((q-1)* ·) hh,
      congrArg (· * q^(d/2+1)) hq',hq']

omit [Fintype K] in
private theorem clear_le {U : Subalgebra K A} {t x : A} (ht : t ∈ U)
    {n m : ℕ} (hx : t^n*x ∈ U) (hl : n ≤ m) : t^m*x ∈ U := by
  have h := U.mul_mem (U.pow_mem ht (m-n)) hx
  rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel hl] at h

theorem offshoot_count (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    Fintype.card (Offshoot K q) = q-1 := by
  obtain ⟨p,e,hc,hp,he,hq'⟩ := char_info hq hK
  let J := Hermitian.fibre q (0:K)
  have heq : Offshoot K q ≃ ↥(J.erase 0) :=
    Equiv.subtypeEquivRight fun x => by simp [J,Hermitian.fibre]
  have hz : (0:K)^q = 0 := zero_pow (by omega)
  have hh : (0:K) ∈ J := by simp [J,Hermitian.fibre,hz]
  rw [Fintype.card_congr heq,Fintype.card_coe,card_erase_of_mem hh]
  exact congrArg (· - 1) (Hermitian.trace_count hp hq' he hK (0:K) hz)

theorem split_parameters (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    ∃ p e : ℕ, CharP K p ∧ p.Prime ∧ 0 < e ∧ q = p^e := by
  exact char_info hq hK

theorem trace_budget (hq : 2 ≤ q) (d : ℕ) :
    1 + (q-1) * ∑ j ∈ range (d+1), q^(d-j) = q^(d+1) := by
  have hh := sum_range_reflect (fun i => q^i) (d+1)
  rw [Nat.add_sub_cancel] at hh
  rw [hh]
  exact geom hq _

theorem genus_bound (hq : 2 ≤ q) (d : ℕ) : genusAt q d ≤ q^(d+1) := by
  have h := genus_formula hq d
  have hp := Nat.one_le_pow (d/2+1) q (by omega)
  omega

theorem Level.clears (L : Level K A q d g) (hq : 2 ≤ q) :
    traceBase L.C ∈ L.P ∧ ∀ x, ∃ n : ℕ, (traceBase L.C)^n * x ∈ L.P := by
  obtain ⟨ht,_,hc⟩ := zero_residue L.φ (traceBase L.C) (L.C.traceUnit 0) hq L.trace
  refine ⟨(L.regular _).mpr ⟨ht,fun i => (L.branch i).trace⟩,fun x => ?_⟩
  obtain ⟨n,hn⟩ := hc x
  choose r hr using fun i => (L.branch i).clears x
  refine ⟨max n (univ.sup r),(L.regular _).mpr ⟨clear_le ht hn (le_max_left ..),fun i => ?_⟩⟩
  exact clear_le (L.branch i).trace (hr i) ((le_sup (f:=r) (mem_univ i)).trans (le_max_right ..))

theorem Level.spaces [IsDomain A] (L : Level K A q d g) (hq : 2 ≤ q)
    (hK : Fintype.card K = q^2) {m : ℕ} (hm : m ≤ (q-1)*q^(d+1)) :
    Nonempty (Spaces K g m) := by
  obtain ⟨p,e,hc,hp,he,hq'⟩ := char_info hq hK
  have hh : Fintype.card (Fin m) ≤ Fintype.card (paths q K d) := by
    rw [Fintype.card_fin, split_count hp hq' he hK]
    exact hm
  obtain ⟨places⟩ := Function.Embedding.nonempty_of_card_le hh
  apply at_paths L.C L.P L.rational L.positive _ L.lower places
  obtain ⟨ht,hclear⟩ := L.clears hq
  choose n hn using fun i => hclear (L.C.x i)
  refine ⟨(traceBase L.C)^(univ.sup n),L.P.pow_mem ht _,fun p => ?_,fun i =>
    clear_le ht (hn i) (le_sup (mem_univ i))⟩
  exact ((L.C.traceUnit 0).pow _ |>.map (L.C.ev p)).ne_zero

end DirectedSteiner.Fixed.Split
