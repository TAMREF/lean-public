import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 17. Finite-dimensional positive extension on the joint
support of finitely many semidefinite representatives. Riesz extension
replaces the topological closed-cone and separation arguments. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower

abbrev Mat (n : Type) := Matrix n n ℝ

namespace Cone
variable {n J : Type} [Fintype n]
variable {A : Mat n}

def q (X : Mat n) (x : n → ℝ) := x ⬝ᵥ X *ᵥ x

theorem qpos (h : A.PosSemidef) (v : n → ℝ) : 0 ≤ q A v := by
  simpa [q] using h.dotProduct_mulVec_nonneg v

theorem swap (h : A.IsHermitian) (v w : n → ℝ) : v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,(isHermitian_iff_isSymm.mp h).eq,dotProduct_comm]

theorem cauchy (h : A.PosSemidef) (v w : n → ℝ) :
    (v ⬝ᵥ A *ᵥ w) ^ 2 ≤ q A v * q A w := by
  have quad (t : ℝ) : 0 ≤ q A v * (t*t) + (2 * (v ⬝ᵥ A *ᵥ w)) * t + q A w := by
    have hz := qpos h (t • v + w)
    simp only [q,mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,dotProduct_smul,
      smul_dotProduct,smul_eq_mul,swap h.1 w v] at hz
    unfold q
    linarith
  have hn := discrim_le_zero quad
  unfold discrim at hn
  linarith

private theorem inverse_on_range (A : Mat n) :
    ∃ R : Mat n, ∀ v, A *ᵥ (R *ᵥ (A *ᵥ v)) = A *ᵥ v := by
  let f := A.mulVecLin
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r,hr⟩ := s.exists_extend
  refine ⟨Matrix.toLin'.symm r,fun v => ?_⟩
  rw [← Matrix.mulVecLin_apply (Matrix.toLin'.symm r),← Matrix.toLin'_apply',LinearEquiv.apply_symm_apply]
  change f ((r.comp f.range.subtype) (f.rangeRestrict v)) = f v
  rw [hr]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))

private theorem support_eq [Fintype J] (Y : J → Mat n) (hy : ∀ j, (Y j).PosSemidef)
    (v w : n → ℝ) (he : (∑ j, Y j) *ᵥ v = (∑ j, Y j) *ᵥ w) (j : J) :
    q (Y j) v = q (Y j) w := by
  have z : q (∑ j, Y j) (v-w) = 0 := by simp [q,mulVec_sub,he]
  have z' : q (Y j) (v-w) = 0 := by
    refine le_antisymm ?_ (qpos (hy j) _)
    rw [q,sum_mulVec,dotProduct_sum] at z
    exact (single_le_sum (f := fun k => q (Y k) (v-w))
      (fun k _ => qpos (hy k) _) (mem_univ j)).trans_eq z
  have vanish (x : n → ℝ) : x ⬝ᵥ ((Y j) *ᵥ (v-w)) = 0 := by
    have hc := cauchy (hy j) x (v-w)
    rw [z',mul_zero] at hc
    exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
  have a := vanish v
  have b := vanish w
  rw [mulVec_sub,dotProduct_sub] at a b
  exact (sub_eq_zero.mp a).trans ((swap (hy j).1 _ _).trans (sub_eq_zero.mp b))

private def admissible (L : (n → ℝ) → n → ℝ) : PointedCone ℝ (Mat n) where
  carrier := {X | ∀ v, 0 ≤ q X (L v)}
  zero_mem' := by intro v; simp [q]
  add_mem' := by
    intro X Y hx hy v
    simpa [q,add_mulVec,dotProduct_add] using add_nonneg (hx v) (hy v)
  smul_mem' := by
    rintro ⟨a,ha⟩ X hx v
    change 0 ≤ q (a • X) (L v)
    simpa [q,smul_mulVec,dotProduct_smul] using mul_nonneg ha (hx v)

private theorem dominates (h : A.PosSemidef) (R X : Mat n) :
    ∃ t : ℝ, ∀ v, 0 ≤ t * q A v + q X (R *ᵥ (A *ᵥ v)) := by
  let c := fun i => q A (R i)
  refine ⟨∑ i, ∑ j, |X i j| * (c i + c j),fun v => ?_⟩
  let y := R *ᵥ (A *ᵥ v)
  have sq (i : n) : (y i)^2 ≤ c i * q A v := cauchy h (R i) v
  change 0 ≤ _ + y ⬝ᵥ X *ᵥ y
  simp only [dotProduct,mulVec,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have hb : |y i * y j| ≤ (c i + c j) * q A v := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq i,sq j,sq_nonneg (y i - y j),sq_nonneg (y i + y j)]
  have hc := mul_le_mul_of_nonneg_left hb (abs_nonneg (X i j))
  rw [← abs_mul] at hc
  nlinarith [(abs_le.mp hc).1]

private theorem extend [Fintype J] (Y : J → Mat n) (hy : ∀ j, (Y j).PosSemidef)
    (f : Mat n →ₗ[ℝ] ℝ)
    (hf : ∀ X ∈ Submodule.span ℝ (Set.range Y), X.PosSemidef → 0 ≤ f X) :
    ∃ g : Mat n →ₗ[ℝ] ℝ, (∀ j, g (Y j) = f (Y j)) ∧ (∀ X, X.PosSemidef → 0 ≤ g X) := by
  let W := ∑ j, Y j
  have hw : W.PosSemidef := posSemidef_sum _ (fun j _ => hy j)
  obtain ⟨R,hr⟩ := inverse_on_range W
  let L := fun v => R *ᵥ (W *ᵥ v)
  let V := Submodule.span ℝ (Set.range Y)
  have gen (j : J) : Y j ∈ V := Submodule.subset_span (Set.mem_range_self j)
  have main (X : Mat n) (hx : X ∈ V) : X.IsHermitian ∧ ∀ v, q X (L v) = q X v := by
    induction hx using Submodule.span_induction with
    | mem X hx =>
      obtain ⟨j,rfl⟩ := hx
      exact ⟨(hy j).1,fun v => support_eq Y hy (L v) v (hr v) j⟩
    | zero => exact ⟨isHermitian_zero,by simp [q]⟩
    | add X Z _ _ a b =>
      refine ⟨a.1.add b.1,fun v => ?_⟩
      simp only [q,add_mulVec,dotProduct_add]
      exact congrArg₂ (· + ·) (a.2 v) (b.2 v)
    | smul a X _ b =>
      refine ⟨b.1.smul (by simp [IsSelfAdjoint]),fun v => ?_⟩
      simp only [q,smul_mulVec,dotProduct_smul]
      exact congrArg (a • ·) (b.2 v)
  have hm : W ∈ V := V.sum_mem (fun j _ => gen j)
  have hn : ∀ x : V, (x : Mat n) ∈ admissible L → 0 ≤ f x := by
    intro x hx
    refine hf x x.2 (posSemidef_iff_dotProduct_mulVec.mpr ⟨(main x x.2).1,fun v => ?_⟩)
    simpa [q] using (hx v).trans_eq ((main x x.2).2 v)
  have cofinal : ∀ X, ∃ x : V, (x : Mat n) + X ∈ admissible L := by
    intro X
    obtain ⟨t,ht⟩ := dominates hw R X
    refine ⟨⟨t • W,V.smul_mem t hm⟩,fun v => ?_⟩
    change 0 ≤ q (t • W + X) (L v)
    have hq := (main W hm).2 v
    simp only [q,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact (show 0 ≤ t * q W (L v) + q X (L v) by rw [hq]; exact ht v)
  obtain ⟨g,he,hg⟩ := riesz_extension (admissible L) (f.toPMap V) hn cofinal
  exact ⟨g,fun j => he ⟨Y j,gen j⟩,fun X hx => hg X (fun v => qpos hx _)⟩

private def raw (g : Mat n →ₗ[ℝ] ℝ) : Mat n := Matrix.of (fun i j => g (Matrix.single j i 1))

private theorem eval_raw (g : Mat n →ₗ[ℝ] ℝ) (X : Mat n) :
    (X * raw g).trace = g X := by
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [trace,diag_apply,raw,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : Matrix.single i j (X i j) = (X i j) • (Matrix.single i j 1 : Mat n) := by
    simp [Matrix.smul_single]
  rw [e,map_smul,smul_eq_mul]
  rfl

private def sym (X : Mat n) := (2 : ℝ)⁻¹ • (X + Xᵀ)

private theorem eval_sym (X Y : Mat n) (hx : X.IsHermitian) :
    (X * sym Y).trace = (X * Y).trace := by
  have he : (X * Yᵀ).trace = (X * Y).trace := by
    rw [← trace_transpose (X * Yᵀ),transpose_mul,transpose_transpose,
      (isHermitian_iff_isSymm.mp hx).eq,trace_mul_comm]
  rw [sym,Matrix.mul_smul,Matrix.mul_add,trace_smul,trace_add,he,smul_eq_mul]
  ring

private theorem trace_outer (X : Mat n) (v : n → ℝ) :
    (vecMulVec v v * X).trace = v ⬝ᵥ X *ᵥ v := by
  simp only [trace,diag_apply,mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [vecMulVec_apply]; ring

/-- Any linear functional nonnegative on the PSD matrices in the span
of a finite PSD family has a single PSD trace representative there. -/
theorem trace_dual [Fintype J] (Y : J → Mat n) (hy : ∀ j, (Y j).PosSemidef)
    (f : Mat n →ₗ[ℝ] ℝ)
    (hf : ∀ X ∈ Submodule.span ℝ (Set.range Y), X.PosSemidef → 0 ≤ f X) :
    ∃ P : Mat n, P.PosSemidef ∧ ∀ j, (Y j * P).trace = f (Y j) := by
  obtain ⟨g,he,hg⟩ := extend Y hy f hf
  refine ⟨sym (raw g),?_,fun j => by rw [eval_sym _ _ (hy j).1,eval_raw,he]⟩
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply isHermitian_iff_isSymm.mpr
    unfold Matrix.IsSymm sym
    rw [transpose_smul,transpose_add,transpose_transpose,add_comm]
  · intro v
    have h : (vecMulVec v v).PosSemidef := by simpa using posSemidef_vecMulVec_self_star v
    rw [star_trivial,← trace_outer,eval_sym _ _ h.1,eval_raw]
    exact hg _ h

end Cone
end DirectedSteiner.Lower
