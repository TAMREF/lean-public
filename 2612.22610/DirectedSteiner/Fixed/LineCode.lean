import DirectedSteiner.Fixed.Tower
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! A product code from polynomials on the affine line. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

set_option maxHeartbeats 4000000

theorem line_code {K : Type} [Field K] [Fintype K] {D w : ℕ}
    (hw : 0 < w) (h : 4*((D+1)*w) ≤ Fintype.card K) :
    Nonempty (Code K D w (4*((D+1)*w))) := by
  let m := 4*((D+1)*w)
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact h : Fintype.card (Fin m) ≤ Fintype.card K)
  let E : Polynomial K →ₗ[K] Vec K m := LinearMap.pi fun i => {
    toFun x := x.eval (z i)
    map_add' := fun _ _ => Polynomial.eval_add
    map_smul' := by
      intro c x
      change (c • x).eval (z i) = c * x.eval (z i)
      rw [← Polynomial.C_mul',Polynomial.eval_mul,Polynomial.eval_C] }
  let F (u : ℕ) := Polynomial.degreeLE K (↑u : WithBot ℕ)
  have mem (u : ℕ) (x : Polynomial K) : x ∈ F u ↔ x.natDegree ≤ u := by
    rw [show F u = Polynomial.degreeLE K (↑u : WithBot ℕ) by rfl,
      Polynomial.mem_degreeLE, Polynomial.natDegree_le_iff_degree_le]
  have hf (u : ℕ) : Module.Finite K (F u) := by
    unfold F
    rw [← Polynomial.degreeLT_succ_eq_degreeLE]
    exact Module.Finite.equiv (Polynomial.degreeLTEquiv K (u+1)).symm
  have hr (u : ℕ) : u+1 ≤ Module.finrank K (F u) + 0 := by
    unfold F
    rw [← Polynomial.degreeLT_succ_eq_degreeLE,(Polynomial.degreeLTEquiv K (u+1)).finrank_eq,
      Module.finrank_pi,Fintype.card_fin,Nat.add_zero]
  let S : Spaces K 0 m := {
    F := Polynomial K
    add := inferInstance
    modK := inferInstance
    pole := F
    finite := hf
    rr := hr
    eval := E
    constants := by
      refine ⟨1,(mem _ _).mpr (by simp),?_⟩
      funext j
      exact Polynomial.eval_one
    nested := fun _ _ huv x hx => (mem _ _).mpr (((mem _ _).mp hx).trans huv)
    products := by
      rintro u v _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      refine ⟨x*y,(mem _ _).mpr ?_,?_⟩
      · exact (Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add ((mem _ _).mp hx) ((mem _ _).mp hy))
      · funext i
        exact Polynomial.eval_mul
    divisor := by
      intro u x hx hn
      have hsub : (zeros (E x)).card ≤ x.roots.toFinset.card := by
        apply card_le_card_of_injOn z _ z.injective.injOn
        intro i hi
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (mem_filter.mp hi).2)
      exact hsub.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' x).trans ((mem _ _).mp hx))) }
  exact ⟨S.code hw (by rw [Nat.add_zero]; exact le_rfl)⟩

end DirectedSteiner.Fixed
