import DirectedSteiner.SAT.Game

/-! First-error mass and the two distinct error bounds of Section 10. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


theorem combine_errors {Q : ℕ} (hq : 0 < Q) (D U : ℕ) (a : ℝ) :
    (Q:ℝ)^(D*U) * (a / (Q:ℝ)^(4*(D*U))) = falseRate D Q U * a := by
  have h : (0:ℝ) < Q := by exact_mod_cast hq
  rw [falseRate,show 4*(D*U) = D*U + 3*(D*U) by omega,pow_add]
  field_simp

theorem output_size {T : Type} [Fintype T] [DecidableEq T] {D U L : ℕ}
    (hd : 0 < D) (hu : 0 < U) (hl : 0 < L) : 2 ≤ Fintype.card (Output T D U L) := by
  have hr : 0 < Fintype.card (Rep D U L) := by
    simp only [Rep,Query,Visit,Fintype.card_prod,Fintype.card_fin]
    positivity
  rw [Fintype.card_fun]
  exact (Encoding.branching T).trans (Nat.le_self_pow hr.ne' _)

theorem cast_limit {Z W : Type} [DecidableEq W] {S : Finset Z} {f : Z → W}
    {Q Y e : ℕ} (h : (S.image f).card * Q^e ≤ Y) (hq : 0 < Q) :
    ((S.image f).card:ℝ) ≤ Y / (Q:ℝ)^e := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem image_mass {h : ℕ} {V : Fin h → Type} {C W Z B : Type} [Fintype W] [DecidableEq W]
    (P : Protocol V Z W C B) (v : History V) (c : C) (i : Fin h) {r : ℝ}
    (hm : ∀ a ∈ P.bad v c i, (((P.codes i (v i)).image (P.read c a i)).card:ℝ) ≤ r) :
    P.mass v c i ≤ (P.keys v c i).card * r := by
  apply Protocol.mass_bound
  intro a ha
  convert! hm a ha using 1
  congr 3
  exact Subsingleton.elim _ _

namespace Family
variable {h d D U L : ℕ} {V : Fin h → Type} {K : Type} [Field K]
    (A : Family V K d D) (N : Nodes K D U) (E : K ≃ (Fin L → Bit))
variable [Fintype K] {T : Type} [Fintype T] [DecidableEq T]
    (m : Encoding.Matching (Fintype.card (Index K d L)) T)

theorem flagged (v : History V) (c : Test K d U) (i : Fin h) :
    (A.game N E m).mass v c i ≤ falseRate D (Fintype.card K) U * Fintype.card (Output T D U L) := by
  let Y := Fintype.card (Output T D U L)
  let Q := Fintype.card K
  have hq : 0 < Q := Fintype.card_pos
  have hx : (A.game N E m).mass v c i ≤
      ((A.game N E m).keys v c i).card * ((Y:ℝ)/(Q:ℝ)^(4*(D*U))) := by
    apply image_mass
    intro a ha
    have hd := (first_flag.mp (mem_filter.mp ha).2).1
    have hp := false_map N E m (A.bound i (v i)) c (a:=a i) hd
    rw [← field_size E] at hp
    exact cast_limit hp hq
  refine hx.trans ?_
  rw [← combine_errors (Q:=Q) hq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast A.key_bound N E m v c i

theorem laws (hh : 0 < h) (hl : 0 < L) :
    (A.game N E m).Laws (honestRate D (Fintype.card K) U) (falseRate D (Fintype.card K) U) where
  stages := hh
  branching := output_size N.pos N.samples hl
  nonnegative₀ := by unfold honestRate; positivity
  nonnegative₁ := by unfold falseRate; positivity
  size i x := allowed_size E m (A.localPoly i x)
  truthful v hv c := ⟨A.honest N v c,mem_filter.mpr ⟨mem_univ _,A.completeness N hv c⟩,
    A.covers N E m v c⟩
  local_flag _ _ _ _ _ _ ha := A.local_error N E m ha
  unflagged _ := A.unflagged N E m
  flagged := A.flagged N E m

end Family
end DirectedSteiner.SAT
