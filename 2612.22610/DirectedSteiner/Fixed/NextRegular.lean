import DirectedSteiner.Fixed.ZeroPath
import DirectedSteiner.Fixed.LocalBasis
import Mathlib.LinearAlgebra.Lagrange

/-! Regularity at all unramified lifts of the zero path. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset Polynomial
open scoped Classical

variable {K A B : Type} [Field K] [Fintype K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] {q : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

private theorem zero_count (hq : 2 ≤ q) (hK : Fintype.card K = q^2) :
    (Hermitian.fibre q (0 : K)).card = q := by
  obtain ⟨p,_,n,hprime,hcard⟩ := FiniteField.card' K
  have hd : q ∣ p^(n:ℕ) := by rw [← hcard,hK]; exact dvd_pow_self _ (by decide)
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hprime).mp hd
  have he' : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at he
    omega
  exact Hermitian.trace_count hprime he he' hK _ (zero_pow (by omega))

private theorem regular_coefficients {R F ι : Type} [CommRing R] [Field F]
    (f : R →+* F) (s : Finset ι) (v : ι → F) (hv : Set.InjOn v s)
    (hn : ∀ i ∈ s, v i ∈ f.range)
    (hi : ∀ i j, i ∈ s → j ∈ s → (v i - v j)⁻¹ ∈ f.range)
    (p : F[X]) (hp : p.degree < s.card) (he : ∀ i ∈ s, p.eval (v i) ∈ f.range) :
    ∀ n, p.coeff n ∈ f.range := by
  let T := (mapRingHom f).range
  have hc {a : F} (ha : a ∈ f.range) : C a ∈ T := by
    obtain ⟨a,rfl⟩ := ha
    exact ⟨C a,map_C f⟩
  have hx : X ∈ T := ⟨X,map_X f⟩
  apply (Polynomial.mem_map_range f).mp
  rw [Lagrange.eq_interpolate hv hp,Lagrange.interpolate_apply]
  apply T.sum_mem
  intro i h
  apply T.mul_mem (hc (he i h))
  unfold Lagrange.basis
  apply T.prod_mem
  intro j hj
  have h' := (mem_erase.mp hj).2
  exact T.mul_mem (hc (hi i j h h')) (T.sub_mem hx (hc (hn j h')))

-- Retain the uniform hypotheses of the frozen extension step.
set_option linter.unusedSectionVars false in
theorem next_regular (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    (φ : A →ₐ[K] SeriesField K) (r : B)
    (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = r^i.val)
    (ψ : K → B →ₐ[K] SeriesField K) (z : SeriesField K)
    (hψ : ∀ c : K, c^q+c = 0 →
      (∀ x, ψ c (algebraMap A B x) = φ x) ∧
      ψ c r = z + algebraMap K (SeriesField K) c ∧ hasValue (ψ c) r c) :
    ∀ y, (∀ c : K, c^q+c = 0 → y ∈ regularAt (ψ c)) ↔
      integralBlock q (regularAt φ) 1 r y := by
  obtain ⟨b,hb⟩ := hb
  let F := algebraMap (PowerSeries K) (SeriesField K)
  let s := Hermitian.fibre q (0 : K)
  have hs : s.card = q := zero_count hq hK
  let v (c : K) := ψ c r
  have hv (c : K) (hc : c ∈ s) : v c = z + algebraMap K (SeriesField K) c :=
    (hψ c (mem_filter.mp hc).2).2.1
  have hinj : Set.InjOn v s := by
    intro i hi j hj he
    rw [hv i hi,hv j hj] at he
    exact (algebraMap K (SeriesField K)).injective (add_left_cancel he)
  have hn (i : K) (hi : i ∈ s) : v i ∈ F.range := by
    obtain ⟨a,ha,_⟩ := (hψ i (mem_filter.mp hi).2).2.2
    exact ⟨a,ha⟩
  have hi (i j : K) (hi : i ∈ s) (hj : j ∈ s) : (v i - v j)⁻¹ ∈ F.range := by
    refine ⟨PowerSeries.C ((i-j)⁻¹),?_⟩
    unfold F
    rw [hv i hi,hv j hj,add_sub_add_left_eq_sub,PowerSeries.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply,map_inv₀,map_sub]
  have ht (k : ℕ) : twist (1:A) k = 1 := by simp [twist]
  intro y
  constructor
  · intro hy
    let f := b.repr y
    have heq : y = ∑ i : Fin q, algebraMap A B (f i) * r^i.val := by
      simpa only [f,hb,Algebra.smul_def] using (b.sum_repr y).symm
    refine ⟨f,?_,by simpa only [ht,one_mul] using heq⟩
    let p : (SeriesField K)[X] := ∑ i : Fin q, C (φ (f i)) * X^i.val
    have hp : p.degree < s.card := by
      rw [hs]
      apply lt_of_le_of_lt (degree_sum_le _ _)
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe q)).mpr
      exact fun i _ => (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
    have he (i : K) (hi : i ∈ s) : p.eval (v i) ∈ F.range := by
      have hc := (mem_filter.mp hi).2
      have hv' : p.eval (v i) = ψ i y := by
        conv_rhs => rw [heq,map_sum]
        simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_mul,map_pow,
          (hψ i hc).1,v]
      rw [hv']
      exact hy i hc
    intro i
    change φ (f i) ∈ F.range
    have h := regular_coefficients F s v hinj hn hi p hp he i.val
    simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_eq_val] using h
  · rintro ⟨f,hf,rfl⟩ c hc
    have hreg := (value_regular (hψ c hc).2.2).1
    apply (regularAt (ψ c)).sum_mem
    intro i _
    apply (regularAt (ψ c)).mul_mem _ ((regularAt (ψ c)).pow_mem hreg _)
    rw [ht,one_mul]
    change ψ c (algebraMap A B (f i)) ∈ F.range
    rw [(hψ c hc).1]
    exact hf i

end DirectedSteiner.Fixed.Split
