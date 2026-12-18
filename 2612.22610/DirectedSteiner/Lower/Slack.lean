import DirectedSteiner.Lower.Factor

/-! Section 16. Homogenize the affine slice with a single scalar.
The slack matrix of any finite family of feasible representatives
has positive semidefinite rank at most the original order plus one. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower

variable {n I J E : Type} [Fintype n] [Fintype I] [Fintype J]
variable [AddCommGroup E] [Module ℝ E]

set_option linter.unusedSectionVars false in
/-- Adding a unit coordinate makes the constant term of an affine objective linear. -/
private theorem augment {Y : Mat n} (hy : Y.PosSemidef) :
    ∃ B : Mat (Option n), B.PosSemidef ∧ B.submatrix some some = Y ∧ B none none = 1 := by
  let e : Option n → Unit ⊕ n := fun i => i.elim (.inl ()) Sum.inr
  let _ : Invertible (1 : Mat Unit) := invertibleOne
  have h : (fromBlocks (1 : Mat Unit) 0 0 Y).PosSemidef := by
    simpa using (PosDef.fromBlocks₁₁ (0 : Matrix Unit n ℝ) Y
      (PosDef.one (n := Unit))).mpr (by simpa using hy)
  exact ⟨_, h.submatrix e, rfl, by simp [e]⟩

omit [Fintype n] in
/-- A zero last coordinate gives a feasible ray, along which a bounded
objective cannot have a negative slope. -/
private theorem homogenize (L : Mat n →ₗ[ℝ] E) (b : E)
    (f : Mat n →ₗ[ℝ] ℝ) (u a : ℝ)
    (hl : ∀ X, X.PosSemidef → L X = b → a ≤ f X + u)
    {Y : Mat n} (hy : Y.PosSemidef) (he : L Y = b)
    {X : Mat n} (hx : X.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (hL : L X = t • b) :
    0 ≤ f X + (u - a) * t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [zero_smul] at hL
    rw [mul_zero, add_zero]
    by_contra! hn
    have hp := neg_pos.mpr hn
    let s := (f Y + u - a + 1) / -f X
    have hs : 0 ≤ s := div_nonneg (by linarith [hl Y hy he]) hp.le
    have hr := hl (Y + s • X) (hy.add (hx.smul hs)) (by simp [he, hL])
    rw [map_add, map_smul, smul_eq_mul] at hr
    have hc : s * -f X = f Y + u - a + 1 := div_mul_cancel₀ _ hp.ne'
    linarith
  · have hr := hl (t⁻¹ • X) (hx.smul (inv_nonneg.mpr ht))
      (by rw [map_smul, hL, inv_smul_smul₀ h.ne'])
    rw [map_smul, smul_eq_mul] at hr
    have hh := mul_le_mul_of_nonneg_left hr ht
    rw [mul_add, mul_inv_cancel_left₀ h.ne'] at hh
    linarith

theorem factor (L : Mat n →ₗ[ℝ] E) (b : E) (Y : J → Mat n)
    (hy : ∀ j, (Y j).PosSemidef) (he : ∀ j, L (Y j) = b)
    (f : I → Mat n →ₗ[ℝ] ℝ) (u a : I → ℝ)
    (hl : ∀ i X, X.PosSemidef → L X = b → a i ≤ f i X + u i) :
    ∃ A : I → Mat (Option n), ∃ B : J → Mat (Option n),
      (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
      ∀ i j, (A i * B j).trace = f i (Y j) + u i - a i := by
  choose B hb hY h₁ using fun j => augment (hy j)
  by_cases h : 0 < Fintype.card (I × J)
  · obtain ⟨_, j₀⟩ := Fintype.card_pos_iff.mp h
    let sub : Mat (Option n) →ₗ[ℝ] Mat n :=
      ⟨⟨fun X => X.submatrix some some, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let t : Mat (Option n) →ₗ[ℝ] ℝ := entryLinearMap ℝ ℝ none none
    have hs (j : J) : sub (B j) = Y j := hY j
    have ht (j : J) : t (B j) = 1 := h₁ j
    have slice (X : Mat (Option n)) (hx : X ∈ Submodule.span ℝ (Set.range B)) :
        L (sub X) = t X • b := by
      induction hx using Submodule.span_induction with
      | mem X h =>
        obtain ⟨j, rfl⟩ := h
        rw [hs, ht, he, one_smul]
      | zero => simp
      | add X Z _ _ hX hZ => rw [map_add, map_add, hX, hZ, map_add, add_smul]
      | smul c X _ hX => rw [map_smul, map_smul, hX, map_smul, smul_assoc]
    let g (i : I) := (f i).comp sub + (u i - a i) • t
    have pos (i : I) (X : Mat (Option n)) (hx : X ∈ Submodule.span ℝ (Set.range B))
        (hp : X.PosSemidef) : 0 ≤ g i X :=
      homogenize L b (f i) (u i) (a i) (hl i) (hy j₀) (he j₀)
        (hp.submatrix some) (hp.diag_nonneg (i := none)) (slice X hx)
    choose A ha hv using fun i => Cone.trace_dual B hb (g i) (pos i)
    refine ⟨A, B, ha, hb, fun i j => ?_⟩
    rw [trace_mul_comm, hv]
    change f i (sub (B j)) + (u i - a i) * t (B j) = _
    rw [ht, hs]
    ring
  · exact ⟨fun _ => 0, B, fun _ => PosSemidef.zero, hb,
      fun i j => (h (Fintype.card_pos_iff.mpr ⟨(i,j)⟩)).elim⟩

end DirectedSteiner.Lower
