import DirectedSteiner.SAT.Interpolation

/-! Lemma 10.1. Restriction preserves true identities. Acceptance of a
false identity forces zeroes at every one of the sampled points. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


abbrev Responses (h : ℕ) (K : Type) (D U : ℕ) := Fin h → Reply K D U

structure Family {h : ℕ} (V : Fin h → Type) (K : Type) [Field K] (d D : ℕ) where
  localPoly : ∀ i, V i → MvPolynomial (Fin d) K
  bound : ∀ i x, (localPoly i x).totalDegree ≤ D-1

variable {h d D U : ℕ} {V : Fin h → Type} {K : Type} [Field K]

namespace Nodes
variable (N : Nodes K D U)

def Accept (a : Responses h K D U) : Prop := (∑ i, N.reply (a i)) = 0

variable [Fintype K]

include N in
theorem half : (D:ℝ) / Fintype.card K ≤ 1/2 := by
  have he := N.fits
  have hd := Nat.le_mul_of_pos_right D N.samples
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).mpr
  exact_mod_cast (by omega : D*2 ≤ 1*Fintype.card K)

end Nodes

namespace Family
variable (A : Family V K d D) (N : Nodes K D U)

def total (v : History V) := ∑ i, A.localPoly i (v i)

def honest (v : History V) (c : Test K d U) : Responses h K D U :=
  fun i => N.truth c (A.localPoly i (v i))

theorem sum_replies (v : History V) (c : Test K d U) :
    (∑ i, N.reply (A.honest N v c i)) = substCurve (N.curve c) (A.total v) := by
  rw [total,map_sum]
  exact sum_congr rfl (fun i _ => N.restriction c (A.bound i _))

theorem completeness {v : History V} (hv : A.total v = 0) (c : Test K d U) :
    N.Accept (A.honest N v c) := by
  rw [Nodes.Accept,A.sum_replies,hv,map_zero]

theorem hits {v : History V} {c : Test K d U} (ha : N.Accept (A.honest N v c)) :
    ∀ j, MvPolynomial.eval (c j) (A.total v) = 0 := by
  rw [Nodes.Accept,A.sum_replies] at ha
  intro j
  have he := subst_eval (N.curve c) (A.total v) (N.seed j)
  rw [ha,Polynomial.eval_zero] at he
  rw [← N.at_seed c j]
  exact he.symm

variable [Fintype K]

def pass (v : History V) := univ.filter fun c : Test K d U => N.Accept (A.honest N v c)

theorem curve {v : History V} (hv : A.total v ≠ 0) :
    ((A.pass N v).card:ℝ) ≤ (Fintype.card (Test K d U):ℝ)*(D / (Fintype.card K:ℝ))^U ∧
    (D / (Fintype.card K:ℝ))^U ≤ (1/2:ℝ)^U ∧
    ∀ c i a, a ≠ A.honest N v c i → D*U < (N.errors a (A.honest N v c i)).card := by
  have hd : (A.total v).totalDegree ≤ D := MvPolynomial.totalDegree_finsetSum_le
    (fun i _ => (A.bound i _).trans (Nat.sub_le _ _))
  refine ⟨?_,pow_le_pow_left₀ (by positivity) N.half _,fun _ _ _ => N.distance⟩
  refine le_trans ?_ (sampled hv hd)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,A.hits N (mem_filter.mp hc).2⟩

end Family
end DirectedSteiner.SAT
