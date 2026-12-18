import DirectedSteiner.Lower.GapSelection

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding
open Models
variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

omit [Fintype T] in
private theorem menu_failure {N : ℕ} {ρ z R : ℝ}
    {w : Strings N → X × X → ℝ} (hz : 1 ≤ z) (h : Thin G w ρ (2*z) R)
    {ok : (X × X → ℝ) → Prop} (hs : LocalCommon G ok ρ z) :
    1 - two (-(N:ℝ)+R) ≤
      ((univ.filter fun y => ¬ok (w y)).card:ℝ) / Fintype.card (Strings N) := by
  let good (y : Strings N) := ok (w y)
  have hg : ((univ.filter good).card:ℝ) / Fintype.card (Strings N) ≤
      two (-(N:ℝ)+R) := by
    simpa [good] using menu_random (fun _ : Unit => (1:ℝ)) (fun _ => zero_le_one)
      (by simp) hz h (fun _ => ok) (fun _ => hs)
  have hn : 0 < (Fintype.card (Strings N):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ((univ.filter good).card:ℝ) / Fintype.card (Strings N) +
      ((univ.filter fun y => ¬good y).card:ℝ) / Fintype.card (Strings N) = 1 := by
    rw [← add_div,← Nat.cast_add,card_filter_add_card_filter_not,card_univ,div_self hn.ne']
  exact (show 1 - two (-(N:ℝ)+R) ≤
    ((univ.filter fun y => ¬good y).card:ℝ) / Fintype.card (Strings N) by linarith only [hsum,hg])

theorem hierarchy_probability {N d : ℕ} {ρ z R : ℝ}
    {w : Strings N → X × X → ℝ} (hz : 1 ≤ z) (h : Thin G w ρ (2*z) R)
    {P : Moments X T → Prop}
    (hp : (P = SA G d ∧ (Fintype.card (SAIndex X T d):ℝ) ≤ z) ∨
      (P = SOS G d ∧ (Fintype.card (SOSIndex X T d):ℝ) ≤ z)) :
    1 - two (-(N:ℝ)+R) ≤
      ((univ.filter fun y => ∃ u, P u ∧ ∃ q : ℝ,
        (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w y e) ∧ ρ * bill G u (w y) < q).card:ℝ) /
        Fintype.card (Strings N) := by
  have hs : LocalCommon G (pointGap G P ρ) ρ z := by
    have enlarge {u : ℝ} (hu : u ≤ z) (hl : LocalCommon G (pointGap G P ρ) ρ u) :
        LocalCommon G (pointGap G P ρ) ρ z := by
      obtain ⟨r,E,fr,ae,me,hr,hsel⟩ := hl
      exact ⟨r,E,fr,ae,me,hr.trans hu,hsel⟩
    rcases hp with ⟨rfl,ha⟩|⟨rfl,ha⟩
    · exact enlarge ha (hierarchy_selection G d ρ).1
    · exact enlarge ha (hierarchy_selection G d ρ).2
  apply (menu_failure hz h hs).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hu,hnot⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hu,?_⟩
  unfold pointGap at hnot
  push Not at hnot
  exact hnot

end DirectedSteiner.Lower.Flow
