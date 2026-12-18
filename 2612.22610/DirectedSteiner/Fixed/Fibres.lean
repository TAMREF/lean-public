import DirectedSteiner.Fixed.Tower
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots

/-! Trace fibres and rational evaluation points over square finite fields. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Hermitian

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {K : Type} [Field K] [Fintype K] {p q e : ℕ}

def fibre (q : ℕ) (a : K) := univ.filter fun y : K => y^q + y = a
abbrev Point (K : Type) [Field K] (q : ℕ) := {z : K × K // z.2^q + z.2 = z.1^(q+1)}

omit [Fintype K] in
private theorem root_bound (Q : Polynomial K) (S : Finset K) (hq : 1 < q)
    (hd : Q.natDegree = q) (h : ∀ x ∈ S, Q.eval x = 0) : S.card ≤ q := by
  have hn : Q ≠ 0 := by
    intro he
    rw [he,Polynomial.natDegree_zero] at hd
    omega
  have hsub : S ⊆ Q.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (h x hx))
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' Q).trans_eq hd))

private theorem fixed_bound (hq : 1 < q) :
    (univ.filter fun x : K => x^q = x).card ≤ q := by
  apply root_bound (Polynomial.X^q - Polynomial.X : Polynomial K) _ hq
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X,Polynomial.natDegree_X_pow]
    exact hq
  · intro x hx
    simpa using sub_eq_zero.mpr (mem_filter.mp hx).2

private theorem fibre_bound (hq : 1 < q) (a : K) : (fibre q a).card ≤ q := by
  have hd : (Polynomial.X^q + Polynomial.X : Polynomial K).natDegree = q := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X,Polynomial.natDegree_X_pow]
    exact hq
  apply root_bound (Polynomial.X^q + Polynomial.X - Polynomial.C a) _ hq
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,hd]
    rw [Polynomial.natDegree_C,hd]
    omega
  · intro x hx
    simpa using sub_eq_zero.mpr (mem_filter.mp hx).2

theorem trace_count [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) (a : K) (ha : a^q = a) :
    (fibre q a).card = q := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hq' : 1 < q := by rw [hq]; exact Nat.one_lt_pow he.ne' hp.one_lt
  let F := univ.filter fun x : K => x^q = x
  have hF (y : K) : y^q + y ∈ F := by
    have hpow : (y^q)^q = y := by
      rw [← pow_mul,← sq,← hK,FiniteField.pow_card]
    have hsum : (y^q+y)^q = (y^q)^q + y^q := by
      rw [hq]
      exact add_pow_char_pow _ _ p e
    exact mem_filter.mpr ⟨mem_univ _,by rw [hsum,hpow,add_comm]⟩
  have total : q^2 = ∑ x ∈ F, (fibre q x).card := by
    rw [← hK,← card_univ]
    exact card_eq_sum_card_fiberwise (f:=fun y : K => y^q+y) (fun y _ => hF y)
  refine le_antisymm (fibre_bound hq' a) ?_
  by_contra! hlt
  have hsum : (∑ x ∈ F, (fibre q x).card) < ∑ _ ∈ F, q :=
    sum_lt_sum (fun x _ => fibre_bound hq' x)
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,hlt⟩
  rw [← total,sum_const,smul_eq_mul,sq] at hsum
  exact hsum.not_ge (Nat.mul_le_mul_right q (fixed_bound hq'))

theorem norm_fixed (hK : Fintype.card K = q^2) (x : K) :
    (x^(q+1))^q = x^(q+1) := by
  rw [pow_succ,mul_pow,← pow_mul,← sq,← hK,FiniteField.pow_card,mul_comm]

theorem points [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) :
    Fintype.card (Point K q) = q^3 := by
  let f (x y : K) := y^q + y = x^(q+1)
  have hcard (x : K) : Fintype.card {y : K // f x y} = q := by
    rw [Fintype.card_subtype]
    exact trace_count hp hq he hK _ (norm_fixed hK x)
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype f),Fintype.card_sigma]
  simp only [hcard,sum_const,card_univ,hK,smul_eq_mul]
  exact (pow_succ q 2).symm

end DirectedSteiner.Fixed.Hermitian
