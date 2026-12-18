import DirectedSteiner.Lower.BoundedCosts

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {V E I : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

def LPfeasible (A : V →ₗ[ℝ] E) (b : E) (L : V →ₗ[ℝ] (I → ℝ)) (c : I → ℝ) (x : V) :=
  A x = b ∧ 0 ≤ L x + c

private theorem slack_section (A : V →ₗ[ℝ] E) (L : V →ₗ[ℝ] (I → ℝ)) :
    ∃ T : (I → ℝ) →ₗ[ℝ] V, (∀ z, A (T z) = 0) ∧
      ∀ x, A x = 0 → L (T (L x)) = L x := by
  let R := L.comp A.ker.subtype
  obtain ⟨S, hS⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  obtain ⟨U, hU⟩ := S.exists_extend
  refine ⟨A.ker.subtype.comp U, fun z => (U z).property, ?_⟩
  intro x hx
  let z := R.rangeRestrict ⟨x, hx⟩
  have hu : U (L x) = S z := LinearMap.congr_fun hU z
  change R (U (L x)) = L x
  rw [hu]
  exact congrArg Subtype.val (LinearMap.congr_fun hS z)

private theorem slack_vanish {A : V →ₗ[ℝ] E} {b : E} {L : V →ₗ[ℝ] (I → ℝ)}
    {c : I → ℝ} {x : V} (hx : LPfeasible A b L c x)
    {f : V →ₗ[ℝ] ℝ} {u t : ℝ} (ht : ∀ y, LPfeasible A b L c y → t ≤ f y + u)
    {w : V} (ha : A w = 0) (hl : L w = 0) : f w = 0 := by
  by_contra hn
  let r := (t - f x - u - 1) / f w
  have hfeas : LPfeasible A b L c (x + r • w) := by
    unfold LPfeasible
    rw [map_add, map_smul, ha, smul_zero, add_zero, map_add, map_smul,
      hl, smul_zero, add_zero]
    exact hx
  have h := ht _ hfeas
  rw [map_add, map_smul, smul_eq_mul, show r * f w = t - f x - u - 1 from
    div_mul_cancel₀ _ hn] at h
  linarith

theorem slack_factor (A : V →ₗ[ℝ] E) (b : E) (L : V →ₗ[ℝ] (I → ℝ)) (c : I → ℝ)
    (h : ∃ x, LPfeasible A b L c x) :
    ∃ (D : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (d : I → ℝ),
      (∀ z, (0 ≤ z ∧ D z = d) ↔ ∃ x, LPfeasible A b L c x ∧ L x + c = z) ∧
      ∀ (f : V →ₗ[ℝ] ℝ) (u : ℝ), (∃ t, ∀ x, LPfeasible A b L c x → t ≤ f x + u) →
      ∃ (g : (I → ℝ) →ₗ[ℝ] ℝ) (v : ℝ), ∀ x, A x = b → f x + u = g (L x + c) + v := by
  obtain ⟨x₀, hx₀⟩ := h
  obtain ⟨T, hA, hL⟩ := slack_section A L
  let D := LinearMap.id - L.comp T
  let z₀ := L x₀ + c
  refine ⟨D, D z₀, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨hz, hD⟩
      have he : L (T (z - z₀)) = z - z₀ := by
        have he : D (z - z₀) = 0 := by rw [map_sub, hD, sub_self]
        exact (sub_eq_zero.mp he).symm
      have hs : L (x₀ + T (z - z₀)) + c = z := by
        rw [map_add, he, add_right_comm, ← show z₀ = L x₀ + c from rfl, add_sub_cancel]
      refine ⟨_, ⟨?_, hs.symm ▸ hz⟩, hs⟩
      rw [map_add, hA, add_zero, hx₀.1]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hx.2, sub_eq_zero.mp ?_⟩
      rw [← map_sub, show z₀ = L x₀ + c from rfl, add_sub_add_right_eq_sub, ← map_sub]
      exact sub_eq_zero.mpr (hL _ (by rw [map_sub, hx.1, hx₀.1, sub_self])).symm
  · rintro f u ⟨t, ht⟩
    let g := f.comp T
    refine ⟨g, f x₀ + u - g z₀, ?_⟩
    intro x hx
    have ha : A (x - x₀) = 0 := by rw [map_sub, hx, hx₀.1, sub_self]
    have he : f ((x - x₀) - T (L (x - x₀))) = 0 :=
      slack_vanish hx₀ ht (by rw [map_sub, hA, ha, sub_self]) (by rw [map_sub, hL _ ha, sub_self])
    rw [map_sub, map_sub] at he
    change f x - f x₀ - g (L (x - x₀)) = 0 at he
    rw [map_sub, map_sub] at he
    unfold z₀
    rw [map_add, map_add g]
    linarith

end DirectedSteiner.Lower
