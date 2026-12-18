import DirectedSteiner.Lower.TestRows

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem affine_slice {J : Type} (F : (I → ℝ) →ₗ[ℝ] (J → ℝ)) :
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      ∃ (L : (J → ℝ) →ₗ[ℝ] E) (b : E), ∀ z, L z = b ↔
        ∃ w, F w = z ∧ ∑ i, w i = 1 := by
  let mass : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ i, w i
      map_add' := by intro x y; simp [sum_add_distrib]
      map_smul' := by intro c x; simp [mul_sum] }
  let U := LinearMap.range (F.prod mass)
  let L := U.mkQ.comp (LinearMap.inl ℝ (J → ℝ) ℝ)
  refine ⟨((J → ℝ) × ℝ) ⧸ U, inferInstance, inferInstance, L, -U.mkQ (0,1), fun z => ?_⟩
  have join : (z,(1:ℝ)) = (z,0) + (0,1) := by simp
  change U.mkQ (z,0) = -U.mkQ (0,1) ↔ _
  rw [← add_eq_zero_iff_eq_neg,← map_add,← join,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨fun ⟨w,hw⟩ => ⟨w,congrArg Prod.fst hw,congrArg Prod.snd hw⟩,
    fun ⟨w,h₁,h₂⟩ => ⟨w,Prod.ext h₁ h₂⟩⟩

theorem project {n : ℕ} {P : Vector V → Prop}
    (h : ∀ (I : Type) [Fintype I] (A : I → Arcs V), (∀ i, G.Feasible (A i)) →
      Tests n (fun w => P (blend w fun i => incidence (A i)))) :
    Represents G (Fintype.card V ^ 2 + n) P := by
  let I := {A : Arcs V // G.Feasible A}
  let A : I → Arcs V := Subtype.val
  obtain ⟨R,hr,hpos,htest⟩ := h I A (fun i => i.property)
  let J := (V × V) ⊕ ↥R
  let row : J → I → ℝ := Sum.elim (fun e i => incidence (A i) e) Subtype.val
  let F : (I → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun w j => mix w (row j)
      map_add' := by
        intro x y
        funext j
        simp [mix,add_mul,sum_add_distrib]
      map_smul' := by
        intro c x
        funext j
        simp [mix,mul_sum,mul_assoc] }
  let π : (J → ℝ) →ₗ[ℝ] Vector V := LinearMap.pi (fun e => LinearMap.proj (.inl e))
  let Y (S : Arcs V) : J → ℝ := if hs : G.Feasible S then fun j => row j ⟨S,hs⟩ else 0
  obtain ⟨E,ae,me,L,b,hL⟩ := affine_slice F
  let _ := ae
  let _ := me
  refine ⟨J,E,inferInstance,ae,me,?_,L,b,Y,π,?_,?_⟩
  · simp only [J,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,pow_two]
    exact Nat.add_le_add_left hr _
  · intro S hs
    let i : I := ⟨S,hs⟩
    have hy : Y S = fun j => row j i := dite_eq_left hs
    rw [hy]
    refine ⟨?_,(hL _).mpr ⟨Pi.single i 1,?_,?_⟩,rfl⟩
    · rintro (e|f)
      · change 0 ≤ incidence (A i) e
        unfold incidence
        split <;> norm_num
      · exact hpos f.val f.property i
    · funext j
      change mix (Pi.single i 1) (row j) = row j i
      simp [mix,Pi.single_apply,ite_mul]
    · simp [Pi.single_apply]
  · intro z hz he
    obtain ⟨w,rfl,hw⟩ := (hL _).mp he
    exact htest w hw (fun f hf => hz (.inr ⟨f,hf⟩))

end DirectedSteiner.Rounding.FiniteLP
