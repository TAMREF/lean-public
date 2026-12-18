import DirectedSteiner.Lower.Slack
import Mathlib.LinearAlgebra.Matrix.Block

/-! Section 19. A partition into transcript rectangles, each with a
local affine formulation, gives a block diagonal factorization. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower

variable {n I J T E : Type} [Fintype n] [Fintype I] [Fintype J] [Fintype T]
    [AddCommGroup E] [Module ℝ E]

private theorem block_psd (M : T → Mat n) (h : ∀ t, (M t).PosSemidef) :
    (blockDiagonal M).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨isHermitian_blockDiagonal_iff.mpr (fun t => (h t).1), fun x => ?_⟩
  have step (i : n) (t : T) :
      (blockDiagonal M *ᵥ x) (i,t) = (M t *ᵥ fun j => x (j,t)) i := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]
  rw [star_trivial, dotProduct, Fintype.sum_prod_type_right]
  apply sum_nonneg
  intro t _
  simp only [step]
  exact Cone.qpos (h t) (fun i => x (i,t))

theorem interactive (rows : T → Finset I) (cols : T → Finset J)
    (partition : ∀ i j, ∃! t, i ∈ rows t ∧ j ∈ cols t)
    (L : T → Mat n →ₗ[ℝ] E) (b : T → E) (Y : T → J → Mat n)
    (f : T → I → Mat n →ₗ[ℝ] ℝ) (u : T → I → ℝ) (a : I → ℝ) (cost : I → J → ℝ)
    (hy : ∀ t j, j ∈ cols t → (Y t j).PosSemidef ∧ L t (Y t j) = b t)
    (hl : ∀ t i, i ∈ rows t → ∀ X, X.PosSemidef → L t X = b t → a i ≤ f t i X + u t i)
    (hc : ∀ t i j, i ∈ rows t → j ∈ cols t → f t i (Y t j) + u t i = cost i j) :
    ∃ A : I → Mat (Option n × T), ∃ B : J → Mat (Option n × T),
      (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
      ∀ i j, (A i * B j).trace = cost i j - a i := by
  choose A B ha hb hv using fun t => @factor n ↥(rows t) ↥(cols t) E _
    (Fintype.ofInjective Subtype.val Subtype.val_injective)
    (Fintype.ofInjective Subtype.val Subtype.val_injective) _ _
    (L t) (b t) (fun j => Y t j)
    (fun j => (hy t j j.property).1) (fun j => (hy t j j.property).2)
    (fun i => f t i) (fun i => u t i) (fun i => a i)
    (fun i => hl t i i.property)
  let R (i : I) (t : T) := if h : i ∈ rows t then A t ⟨i,h⟩ else 0
  let C (j : J) (t : T) := if h : j ∈ cols t then B t ⟨j,h⟩ else 0
  refine ⟨fun i => blockDiagonal (R i), fun j => blockDiagonal (C j),
    fun i => block_psd _ ?_, fun j => block_psd _ ?_, fun i j => ?_⟩
  · intro t
    unfold R
    split
    · exact ha _ _
    · exact PosSemidef.zero
  · intro t
    unfold C
    split
    · exact hb _ _
    · exact PosSemidef.zero
  · obtain ⟨t, ⟨hi,hj⟩, hu⟩ := partition i j
    rw [← blockDiagonal_mul, trace_blockDiagonal, Fintype.sum_eq_single t]
    · simp only [R, C, dite_eq_left hi, dite_eq_left hj, hv]
      rw [hc t i j hi hj]
    · intro s hne
      by_cases hs : i ∈ rows s
      · have hn : j ∉ cols s := fun hs' => hne (hu s ⟨hs,hs'⟩)
        simp [C, hn]
      · simp [R, hs]

end DirectedSteiner.Lower
