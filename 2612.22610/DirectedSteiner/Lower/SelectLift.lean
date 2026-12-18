import DirectedSteiner.Lower.SelectStrings

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower

variable {X T r E : Type} [Fintype X] [Fintype r] [AddCommGroup E] [Module ℝ E]
    {b : ℕ} {Γ ρ : ℝ} {G : Layered X T}

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem product_trace_nonneg {n : Type} [Fintype n] {A Z : Mat n}
    (ha : A.PosSemidef) (hz : Z.PosSemidef) : 0 ≤ (A * Z).trace := by
  have gram : ∃ T : Mat n, A = Tᴴ * T := by
    open scoped MatrixOrder in
      exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨T,ht⟩ := gram
  have h := (hz.mul_mul_conjTranspose_same T).trace_nonneg
  rw [trace_mul_cycle,← ht] at h
  exact h

theorem select_lift (hs : G.Spans G.arcs) (hr : 0 < ρ)
    (h : Selects G (TwoPrices Γ) ρ b r E) :
    HasFormulation G Γ ρ (Option r × Transcript b) ℝ := by
  let w (x : X × X → Bool) (e : X × X) := if x e then Γ else (1:ℝ)
  have hw (x) : TwoPrices Γ (w x) := by
    intro e
    unfold w
    split <;> simp
  let valid := univ.filter fun A => G.Valid A ∧ G.Spans A
  have hne : valid.Nonempty := ⟨G.arcs,mem_filter.mpr
    ⟨mem_univ _,G.valid_iff.mpr (Subset.refl _),hs⟩⟩
  choose U hU hmin using fun x => exists_min_image valid (fun A => ∑ e ∈ A, w x e) hne
  let shift (x) := (∑ e ∈ U x, w x e) / ρ
  have he (x) : ρ * shift x = ∑ e ∈ U x, w x e := mul_div_cancel₀ _ hr.ne'
  have hlo (x A) (ha : G.Valid A) (hsp : G.Spans A) :
      ρ * shift x ≤ ∑ e ∈ A, w x e := by
    rw [he]
    exact hmin x A (mem_filter.mpr ⟨mem_univ _,ha,hsp⟩)
  let trees := {A : Finset (X × X) // Minimal G A}
  obtain ⟨R,C,hR,hC,hval⟩ := select_factor hr h w (fun j : trees => j.val) shift hw
    (fun j => j.property) hlo
  refine ⟨0,0,fun A => if ha : Minimal G A then C ⟨A,ha⟩ else 0,?_⟩
  intro y hy
  let x (e) := decide (y e = Γ)
  have hxy : w x = y := by
    funext e
    unfold w x
    by_cases he : y e = Γ
    · simp [he]
    · simp only [decide_eq_true_eq,ite_eq_right he]
      exact ((hy e).resolve_right he).symm
  rw [← hxy]
  refine ⟨(traceLinearMap _ ℝ ℝ).comp (LinearMap.mulLeft ℝ (R x)),shift x,?_,?_⟩
  · intro A ht hsp hm
    have ha : Minimal G A := ⟨ht,hsp,hm⟩
    simp only [dite_eq_left ha]
    refine ⟨hC _,rfl,?_⟩
    change (R x * C ⟨A,ha⟩).trace + shift x = _
    rw [hval, sub_add_cancel]
  · intro Z hz _ q hq
    have hopt := (mem_filter.mp (hU x)).2
    apply (hq (U x) hopt.1 hopt.2).trans
    change _ ≤ ρ * ((R x * Z).trace + shift x)
    rw [mul_add, he]
    exact le_add_of_nonneg_left (mul_nonneg hr.le (product_trace_nonneg (hR x) hz))

theorem discrete_selection
    (L : Transcript b → Mat r →ₗ[ℝ] E) (z : Transcript b → E)
    (label : Finset (X × X) → Transcript b) (Y : Finset (X × X) → Mat r)
    (f : (X × X → ℝ) → Transcript b → Mat r →ₗ[ℝ] ℝ)
    (u : (X × X → ℝ) → Transcript b → ℝ)
    (he : ∀ w, TwoPrices Γ w → ∀ A, Minimal G A →
      (Y A).PosSemidef ∧ L (label A) (Y A) = z (label A) ∧
      f w (label A) (Y A) + u w (label A) = ∑ e ∈ A, w e)
    (hb : ∀ w, TwoPrices Γ w → ∀ t (Z : Mat r), Z.PosSemidef → L t Z = z t →
      ∀ q : ℝ, (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) →
        q ≤ ρ * (f w t Z + u w t)) :
    Selects G (TwoPrices Γ) ρ b r E := by
  let D : Dialogue X b := fun i _ => .inr (fun A => label (A ∩ G.arcs) i)
  refine ⟨D,L,z,fun _ => Y,fun t w => f w t,fun t w => u w t,?_⟩
  intro w hw A ha t ht
  have heq : t = label A := by
    have eq : t = label (A ∩ G.arcs) := funext fun i => ht i
    rwa [inter_eq_left.mpr (G.valid_iff.mp ha.1.1)] at eq
  subst t
  obtain ⟨hp,hz,hval⟩ := he w hw A ha
  exact ⟨hp,hz,hval,hb w hw (label A)⟩

end DirectedSteiner.Lower
