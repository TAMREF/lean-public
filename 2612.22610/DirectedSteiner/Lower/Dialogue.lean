import DirectedSteiner.Lower.PortRank
import DirectedSteiner.Lower.Rectangles
import DirectedSteiner.Lower.Shatter

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models

variable {X T : Type} {b : ℕ}

abbrev Transcript (b : ℕ) := Fin b → Bool

/-- A node sees only the preceding bits and selects a speaker and one local query. -/
abbrev Dialogue (X : Type) (b : ℕ) :=
  (i : Fin b) → (Fin i.val → Bool) →
    ((X × X → ℝ) → Bool) ⊕ (Finset (X × X) → Bool)

def follows (D : Dialogue X b) (w : X × X → ℝ) (A : Finset (X × X)) (t : Transcript b) :=
  ∀ i, t i = (D i (fun j => t ⟨j.val,j.isLt.trans i.isLt⟩)).elim (· w) (· A)

def Minimal (G : Layered X T) (A : Finset (X × X)) :=
  G.Tree A ∧ G.Spans A ∧ ∀ D ⊆ A, G.Spans D → D = A

def Selects (G : Layered X T) (ok : (X × X → ℝ) → Prop) (ρ : ℝ)
    (b : ℕ) (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E] :=
  ∃ (D : Dialogue X b) (L : Transcript b → Mat r →ₗ[ℝ] E) (z : Transcript b → E)
    (Y : Transcript b → Finset (X × X) → Mat r)
    (f : Transcript b → (X × X → ℝ) → Mat r →ₗ[ℝ] ℝ)
    (u : Transcript b → (X × X → ℝ) → ℝ),
    ∀ w, ok w → ∀ A, Minimal G A → ∀ t, follows D w A t →
      (Y t A).PosSemidef ∧ L t (Y t A) = z t ∧
      f t w (Y t A) + u t w = ∑ e ∈ A, w e ∧
      ∀ Z : Mat r, Z.PosSemidef → L t Z = z t → ∀ q : ℝ,
        (∀ U, G.Valid U → G.Spans U → q ≤ ∑ e ∈ U, w e) → q ≤ ρ * (f t w Z + u t w)

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem terminal_transcript (D : Dialogue X b) (w : X × X → ℝ) (A : Finset (X × X)) :
    ∃! t, follows D w A t := by
  let wf : WellFounded ((· < ·) : Fin b → Fin b → Prop) := wellFounded_lt
  let query (i : Fin b) (prev : ∀ j : Fin b, j < i → Bool) :=
    (D i (fun j => prev ⟨j.val,j.isLt.trans i.isLt⟩ j.isLt)).elim (· w) (· A)
  let t : Transcript b := wf.fix query
  have ht : follows D w A t := by
    intro i
    exact wf.fix_eq query i
  refine ⟨t,ht,?_⟩
  intro u hu
  funext i
  induction i using wf.induction with
  | h i ih =>
    have hprev : (fun j : Fin i.val => u ⟨j.val,j.isLt.trans i.isLt⟩) =
        fun j => t ⟨j.val,j.isLt.trans i.isLt⟩ :=
      funext fun j => ih _ j.isLt
    rw [hu i,ht i,hprev]

private theorem mix_transcript {D : Dialogue X b} {w w' : X × X → ℝ} {A A' : Finset (X × X)}
    {t : Transcript b} (hl : follows D w A' t) (hr : follows D w' A t) : follows D w A t := by
  intro i
  specialize hl i
  specialize hr i
  cases h : D i (fun j => t ⟨j.val,j.isLt.trans i.isLt⟩) with
  | inl f => rw [h] at hl; exact hl
  | inr g => rw [h] at hr; exact hr

theorem transcript_rectangles {I J : Type} [Fintype I] [Fintype J]
    (D : Dialogue X b) (w : I → X × X → ℝ) (A : J → Finset (X × X)) :
    ∃ (rows : Transcript b → Finset I) (cols : Transcript b → Finset J),
      (∀ i j, ∃! t, i ∈ rows t ∧ j ∈ cols t) ∧
      ∀ t i j, i ∈ rows t ∧ j ∈ cols t ↔ follows D (w i) (A j) t := by
  let rows (t : Transcript b) := univ.filter fun i => ∃ j, follows D (w i) (A j) t
  let cols (t : Transcript b) := univ.filter fun j => ∃ i, follows D (w i) (A j) t
  have rect (t : Transcript b) (i : I) (j : J) :
      i ∈ rows t ∧ j ∈ cols t ↔ follows D (w i) (A j) t := by
    simp only [rows,cols,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨_,hl⟩,⟨_,hr⟩⟩
      exact mix_transcript hl hr
    · intro h
      exact ⟨⟨j,h⟩,⟨i,h⟩⟩
  refine ⟨rows,cols,?_,rect⟩
  intro i j
  obtain ⟨t,ht,hu⟩ := terminal_transcript D (w i) (A j)
  exact ⟨t,(rect _ _ _).mpr ht,fun t' h => hu t' ((rect _ _ _).mp h)⟩

theorem select_factor {I J r E : Type} [Fintype I] [Fintype J] [Fintype r]
    [AddCommGroup E] [Module ℝ E] {G : Layered X T} {ok : (X × X → ℝ) → Prop} {ρ : ℝ}
    (hρ : 0 < ρ) (scheme : Selects G ok ρ b r E)
    (w : I → X × X → ℝ) (A : J → Finset (X × X)) (shift : I → ℝ)
    (hw : ∀ i, ok (w i)) (ha : ∀ j, Minimal G (A j))
    (hl : ∀ i U, G.Valid U → G.Spans U → ρ * shift i ≤ ∑ e ∈ U, w i e) :
    ∃ R : I → Mat (Option r × Transcript b), ∃ C : J → Mat (Option r × Transcript b),
      (∀ i, (R i).PosSemidef) ∧ (∀ j, (C j).PosSemidef) ∧
      ∀ i j, (R i * C j).trace = (∑ e ∈ A j, w i e) - shift i := by
  obtain ⟨D,L,z,Y,f,u,h⟩ := scheme
  obtain ⟨rows,cols,partition,rect⟩ := transcript_rectangles D w A
  let R (t : Transcript b) := (rows t).filter fun _ => (cols t).Nonempty
  let C (t : Transcript b) := (cols t).filter fun _ => (rows t).Nonempty
  have part (i : I) (j : J) : ∃! t, i ∈ R t ∧ j ∈ C t := by
    obtain ⟨t,⟨hi,hj⟩,hu⟩ := partition i j
    exact ⟨t,⟨mem_filter.mpr ⟨hi,j,hj⟩,mem_filter.mpr ⟨hj,i,hi⟩⟩,
      fun t' ht' => hu t' ⟨(mem_filter.mp ht'.1).1,(mem_filter.mp ht'.2).1⟩⟩
  have good (t : Transcript b) (i : I) (j : J) (hi : i ∈ rows t) (hj : j ∈ cols t) :=
    h (w i) (hw i) (A j) (ha j) t ((rect t i j).mp ⟨hi,hj⟩)
  refine interactive R C part L z (fun t j => Y t (A j)) (fun t i => f t (w i))
    (fun t i => u t (w i)) shift (fun i j => ∑ e ∈ A j, w i e) ?_ ?_ ?_
  · intro t j hj
    obtain ⟨hc,i,hr⟩ := mem_filter.mp hj
    exact ⟨(good t i j hr hc).1,(good t i j hr hc).2.1⟩
  · intro t i hi Z hz he
    obtain ⟨hr,j,hc⟩ := mem_filter.mp hi
    exact le_of_mul_le_mul_left ((good t i j hr hc).2.2.2 Z hz he _ (hl i)) hρ
  · intro t i j hi hj
    exact (good t i j (mem_filter.mp hi).1 (mem_filter.mp hj).1).2.2.1

end DirectedSteiner.Lower
