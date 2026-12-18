import DirectedSteiner.Fixed.StageIdentity

/-! Retrieval with quasi-polylogarithmic address and answer lengths. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Binary.Design

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem cast_bound {X : Type} {n : ℕ} {i j : Fintype X}
    (h : @Fintype.card X i ≤ n) : @Fintype.card X j ≤ n := by
  rw [Subsingleton.elim j i]
  exact h

private theorem same_image {X Y : Type} {d e : DecidableEq Y} (f : X → Y) (s : Finset X) :
    @Finset.image X Y d f s = @Finset.image X Y e f s := by
  rw [Subsingleton.elim d e]

private theorem package_reader {J U T : Type} [Fintype J] [Fintype U] [Fintype T]
    [DecidableEq U] {C : ℝ} (A : (J → Bit) → Address U → Answer T)
    (Δ : J → Address U) (D : J → Answer T → Bit)
    (hcost : (↑(1+Fintype.card U+Fintype.card T:ℕ):ℝ) ≤ two (C * psiOne (Fintype.card J)))
    (hx : ∀ x i y, D i (A x y) + D i (A x (y + Δ i)) = x i) :
    ∃ (U T : Type) (fu : Fintype U) (ft : Fintype T) (du : DecidableEq U)
      (A : (J → Bit) → Address U → Answer T)
      (Δ : J → Address U) (D : J → Answer T → Bit),
      letI : Fintype U := fu
      letI : Fintype T := ft
      letI : DecidableEq U := du
      (↑(1+Fintype.card U+Fintype.card T:ℕ):ℝ) ≤ two (C * psiOne (Fintype.card J)) ∧
      (∀ x i y, D i (A x y) + D i (A x (y + Δ i)) = x i) ∧
      ∃ R : Reader J (Entry U T) (Output U),
        R.blank = blank ∧ R.ask = query Δ D ∧ (∀ x, R.entries x = univ.image (tag A x)) ∧
        (∀ x i β, x i ≠ β → ((R.entries x).image (R.ask i β)).card = 2^Fintype.card U) := by
  obtain ⟨R,hb,hq,he,hf⟩ := reader A Δ D hx
  refine ⟨U,T,inferInstance,inferInstance,inferInstance,A,Δ,D,hcost,hx,R,hb,hq,?_,hf⟩
  exact fun x => (he x).trans (same_image _ _)

private theorem reader_on_cells {J U T : Type} [Fintype J] [Fintype U] [Fintype T]
    {j : ℕ} {C : ℝ} (hJ : Fintype.card J ≤ 2^widthAt j)
    (hC : (↑(1+2*budget j:ℕ):ℝ) ≤ two (C * psiOne (Fintype.card J)))
    (s : U → Finset (Fin (widthAt j))) (r : T → Finset (Fin (widthAt j)))
    (f : T → (U → Bit) → Bit) (hs : Function.Injective s) (hr : Function.Injective r)
    (hu : ∀ u, (s u).card ≤ 1+64*j) (ht : ∀ t, (r t).card ≤ capAt j)
    (hf : ∀ (y : U → Bit) (l : Fin (widthAt j) → Bit),
      (∑ t, (∏ i ∈ r t, l i) * (f t y + f t (y + fun u => ∏ i ∈ s u, l i))) =
      ∏ i, l i) :
    ∃ (U T : Type) (fu : Fintype U) (ft : Fintype T) (du : DecidableEq U)
      (A : (J → Bit) → Address U → Answer T)
      (Δ : J → Address U) (D : J → Answer T → Bit),
      letI : Fintype U := fu
      letI : Fintype T := ft
      letI : DecidableEq U := du
      (↑(1+Fintype.card U+Fintype.card T:ℕ):ℝ) ≤ two (C * psiOne (Fintype.card J)) ∧
      (∀ x i y, D i (A x y) + D i (A x (y + Δ i)) = x i) ∧
      ∃ R : Reader J (Entry U T) (Output U),
        R.blank = blank ∧ R.ask = query Δ D ∧ (∀ x, R.entries x = univ.image (tag A x)) ∧
        (∀ x i β, x i ≠ β → ((R.entries x).image (R.ask i β)).card = 2^Fintype.card U) := by
  have ha : Fintype.card (Cell s) ≤ budget j := by
    have hcap : 1+64*j ≤ capAt j := by unfold capAt; omega
    have hu' := cell_bound s hs (fun u => (hu u).trans hcap)
    rw [Fintype.card_fin] at hu'
    exact cast_bound hu'
  have hb : Fintype.card (Cell r) ≤ budget j := by
    have ht' := cell_bound r hr ht
    rw [Fintype.card_fin] at ht'
    exact cast_bound ht'
  obtain ⟨e⟩ : Nonempty (J ↪ (Fin (widthAt j) → Bit)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact hJ
  let A := fun x : J → Bit => store s r f (Function.extend e x (fun _ => 0))
  let Δ := fun i : J => shift s (e i)
  let D := fun i : J => decode r (e i)
  have hx : ∀ x i y, D i (A x y) + D i (A x (y + Δ i)) = x i := by
    intro x i y
    exact (identity s r f hf (Function.extend e x (fun _ => 0)) (e i) y).trans
      (e.injective.extend_apply _ _ i)
  have hn : 1+Fintype.card (Cell s)+Fintype.card (Cell r) ≤ 1+2*budget j := by omega
  exact package_reader A Δ D ((Nat.cast_le.mpr hn).trans hC) hx

theorem short_reader :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J →
      ∃ (U T : Type) (fu : Fintype U) (ft : Fintype T) (du : DecidableEq U)
        (A : (J → Bit) → Address U → Answer T)
        (Δ : J → Address U) (D : J → Answer T → Bit),
        letI : Fintype U := fu
        letI : Fintype T := ft
        letI : DecidableEq U := du
        (↑(1+Fintype.card U+Fintype.card T:ℕ):ℝ) ≤ two (C * psiOne (Fintype.card J)) ∧
        (∀ x i y, D i (A x y) + D i (A x (y + Δ i)) = x i) ∧
        ∃ R : Reader J (Entry U T) (Output U),
          R.blank = blank ∧ R.ask = query Δ D ∧ (∀ x, R.entries x = univ.image (tag A x)) ∧
          (∀ x i β, x i ≠ β → ((R.entries x).image (R.ask i β)).card = 2^Fintype.card U) := by
  obtain ⟨C,hC,h⟩ := choose_stage
  refine ⟨C,hC,?_⟩
  intro J _ hJ
  obtain ⟨j,hsize,hbudget⟩ := h _ hJ
  obtain ⟨U,T,fu,ft,s,r,f,hs,hr,hu,ht,hf⟩ := stage_identity j
  exact @reader_on_cells J U T _ fu ft j C hsize hbudget s r f hs hr hu ht hf

end DirectedSteiner.Fixed.Binary.Design
