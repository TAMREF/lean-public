import ATSP.Parameters

/-!
The scalar part of the two-walk path transfer. The two construction bounds
remain explicit hypotheses; this file proves their combination and the
resulting envelope without dividing by either the mass or the LP value.
-/

namespace ATSP

noncomputable section

/-- The value at the meeting point of the two path-completion bounds. -/
def pathMeetingFactor (κ ρ : ℝ) : ℝ :=
  4 * κ + 5 - (4 * κ + 4) / (ρ - κ)

/-- The path factor obtained by comparing the two completed walks. -/
def pathTransferFactor (κ ρ : ℝ) : ℝ := max ρ (pathMeetingFactor κ ρ)

/-- The two coefficients left after eliminating the component diameter sum. -/
def pathEnvelopeCoefficient (κ ρ τ : ℝ) : ℝ :=
  min (ρ - 1 - (ρ - 2 * κ - 3) * (ρ - κ - 1) / (ρ - κ - 2) * τ)
    (ρ + κ - (ρ - κ - 1) * τ)

private theorem path_denominators {κ ρ : ℝ} (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) :
    0 < ρ - κ ∧ 0 < ρ - κ - 1 ∧ 0 < ρ - κ - 2 ∧ 0 ≤ ρ - 2 * κ - 3 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The lower envelope is bounded by its values at zero and at the meeting
point. The proof uses affine identities on each side of that point. -/
theorem path_envelope_coefficient_le {κ ρ τ : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    pathEnvelopeCoefficient κ ρ τ ≤ (pathTransferFactor κ ρ - 1) * (2 - τ) / 2 := by
  obtain ⟨ha, _, hb, _⟩ := path_denominators hκ hρ
  have hRρ : 0 ≤ pathTransferFactor κ ρ - ρ := sub_nonneg.mpr (le_max_left ..)
  have hRH : 0 ≤ pathTransferFactor κ ρ - pathMeetingFactor κ ρ :=
    sub_nonneg.mpr (le_max_right ..)
  unfold pathEnvelopeCoefficient
  by_cases hsplit : (ρ - κ - 1) * τ ≤ ρ - κ - 2
  · apply (min_le_left ..).trans
    have h₁ := mul_nonneg (sub_nonneg.mpr hsplit) hRρ
    have h₂ := mul_nonneg (mul_nonneg hτ0 ha.le) hRH
    have hid :
        2 * (ρ - κ - 2) *
            ((pathTransferFactor κ ρ - 1) * (2 - τ) / 2 -
              (ρ - 1 - (ρ - 2 * κ - 3) * (ρ - κ - 1) / (ρ - κ - 2) * τ)) =
          2 * (ρ - κ - 2 - (ρ - κ - 1) * τ) * (pathTransferFactor κ ρ - ρ) +
            τ * (ρ - κ) * (pathTransferFactor κ ρ - pathMeetingFactor κ ρ) := by
      unfold pathMeetingFactor
      field_simp
      ring
    nlinarith
  · apply (min_le_right ..).trans
    have h₁ := mul_nonneg (show 0 ≤ 2 - τ by linarith) hRH
    have h₂ := mul_nonneg (div_nonneg (show 0 ≤ 2 * (ρ - 3 * κ - 2) by linarith) ha.le)
      (show 0 ≤ (ρ - κ - 1) * τ - (ρ - κ - 2) by linarith)
    have hid :
        2 * ((pathTransferFactor κ ρ - 1) * (2 - τ) / 2 -
          (ρ + κ - (ρ - κ - 1) * τ)) =
        (2 - τ) * (pathTransferFactor κ ρ - pathMeetingFactor κ ρ) +
          (2 * (ρ - 3 * κ - 2) / (ρ - κ)) *
            ((ρ - κ - 1) * τ - (ρ - κ - 2)) := by
      unfold pathMeetingFactor
      field_simp
      ring
    linarith

/-- Both envelope coefficients are nonnegative on the normalized interval. -/
theorem path_envelope_coefficient_nonneg {κ ρ τ : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) (_hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ pathEnvelopeCoefficient κ ρ τ := by
  obtain ⟨_, ha, hb, he⟩ := path_denominators hκ hρ
  unfold pathEnvelopeCoefficient
  apply le_min
  · have hτ := mul_le_mul_of_nonneg_left hτ1
      (div_nonneg (mul_nonneg he ha.le) hb.le)
    have hid : ρ - 1 - (ρ - 2 * κ - 3) * (ρ - κ - 1) / (ρ - κ - 2) =
        2 * κ + 1 + (κ + 1) / (ρ - κ - 2) := by
      field_simp
      ring
    have hquot : 0 ≤ (κ + 1) / (ρ - κ - 2) :=
      div_nonneg (by linarith) hb.le
    linarith
  · have hτ := mul_le_mul_of_nonneg_left hτ1 ha.le
    linarith

/-- The convex combination of the two certificates cancels the diameter sum. -/
theorem twoWalk_combined_bound {κ ρ τ M D LP C : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ)
    (hkeep : C ≤ LP + (ρ - 1 - (ρ - κ - 1) * τ) * M + (κ + 1) * D)
    (hmax : C ≤ LP + (ρ - 1) * M - (ρ - 2 * κ - 3) * D) :
    C ≤ LP +
      (ρ - 1 - (ρ - 2 * κ - 3) * (ρ - κ - 1) / (ρ - κ - 2) * τ) * M := by
  obtain ⟨_, _, hb, he⟩ := path_denominators hκ hρ
  apply le_of_mul_le_mul_left (a := ρ - κ - 2) ?_ hb
  have h₁ := mul_le_mul_of_nonneg_left hkeep he
  have h₂ := mul_le_mul_of_nonneg_left hmax (show 0 ≤ κ + 1 by linarith)
  have hid : (ρ - κ - 2) *
        (LP + (ρ - 1 - (ρ - 2 * κ - 3) * (ρ - κ - 1) / (ρ - κ - 2) * τ) * M) =
      (ρ - 2 * κ - 3) * (LP + (ρ - 1 - (ρ - κ - 1) * τ) * M + (κ + 1) * D) +
        (κ + 1) * (LP + (ρ - 1) * M - (ρ - 2 * κ - 3) * D) := by
    field_simp
    ring
  rw [hid]
  nlinarith

/-- Keep the lower envelope until after the common diameter sum is eliminated. -/
theorem twoWalk_envelope_bound {κ ρ τ M D LP C : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) (hDM : D ≤ M)
    (hkeep : C ≤ LP + (ρ - 1 - (ρ - κ - 1) * τ) * M + (κ + 1) * D)
    (hmax : C ≤ LP + (ρ - 1) * M - (ρ - 2 * κ - 3) * D) :
    C ≤ LP + pathEnvelopeCoefficient κ ρ τ * M := by
  have hcombined := twoWalk_combined_bound hκ hρ hkeep hmax
  have hdiam := mul_le_mul_of_nonneg_left hDM (show 0 ≤ κ + 1 by linarith)
  have hsecond : C ≤ LP + (ρ + κ - (ρ - κ - 1) * τ) * M := by
    nlinarith
  unfold pathEnvelopeCoefficient
  rcases le_total (ρ - 1 - (ρ - 2 * κ - 3) * (ρ - κ - 1) / (ρ - κ - 2) * τ)
    (ρ + κ - (ρ - κ - 1) * τ) with h | h
  · rw [min_eq_left h]
    exact hcombined
  · rw [min_eq_right h]
    exact hsecond

/-- Two certified completed-walk costs imply the path-transfer factor. Zero
mass and zero LP value are included: neither is required to be positive. -/
theorem twoWalk_completion_bound {κ ρ τ M D LP C : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hD0 : 0 ≤ D) (hDM : D ≤ M) (hMass : M ≤ 2 * LP / (2 - τ))
    (hkeep : C ≤ LP + (ρ - 1 - (ρ - κ - 1) * τ) * M + (κ + 1) * D)
    (hmax : C ≤ LP + (ρ - 1) * M - (ρ - 2 * κ - 3) * D) :
    C ≤ pathTransferFactor κ ρ * LP := by
  have hden : 0 < 2 - τ := by linarith
  have hM0 := hD0.trans hDM
  have hmass := (le_div_iff₀ hden).mp hMass
  have hLP : 0 ≤ LP := by nlinarith [mul_nonneg hM0 hden.le]
  have hE0 := path_envelope_coefficient_nonneg hκ hρ hτ0 hτ1
  have hE := path_envelope_coefficient_le hκ hρ hτ0 hτ1
  have hbound := twoWalk_envelope_bound hκ hρ hDM hkeep hmax
  have hscaled := mul_le_mul_of_nonneg_left hmass hE0
  have hratio := mul_le_mul_of_nonneg_right hE (show 0 ≤ 2 * LP by positivity)
  nlinarith

/-- The ratio form of the lower-envelope calculation. -/
theorem path_envelope_le_factor {κ ρ τ : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    1 + 2 / (2 - τ) * pathEnvelopeCoefficient κ ρ τ ≤ pathTransferFactor κ ρ := by
  have hden : 0 < 2 - τ := by linarith
  have hcoef := path_envelope_coefficient_le hκ hρ hτ0 hτ1
  have hdiv : 2 * pathEnvelopeCoefficient κ ρ τ / (2 - τ) ≤ pathTransferFactor κ ρ - 1 :=
    (div_le_iff₀ hden).mpr (by linarith)
  rw [div_mul_eq_mul_div]
  linarith

/-- Substituting the mass bound after taking the lower envelope gives the
manuscript's normalized ratio, also when the mass or LP value is zero. -/
theorem twoWalk_ratio_bound {κ ρ τ M D LP C : ℝ}
    (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hDM : D ≤ M) (hMass : M ≤ 2 * LP / (2 - τ))
    (hkeep : C ≤ LP + (ρ - 1 - (ρ - κ - 1) * τ) * M + (κ + 1) * D)
    (hmax : C ≤ LP + (ρ - 1) * M - (ρ - 2 * κ - 3) * D) :
    C ≤ (1 + 2 / (2 - τ) * pathEnvelopeCoefficient κ ρ τ) * LP := by
  have hE0 := path_envelope_coefficient_nonneg hκ hρ hτ0 hτ1
  have hscaled := mul_le_mul_of_nonneg_left hMass hE0
  calc
    C ≤ LP + pathEnvelopeCoefficient κ ρ τ * M :=
      twoWalk_envelope_bound hκ hρ hDM hkeep hmax
    _ ≤ LP + pathEnvelopeCoefficient κ ρ τ * (2 * LP / (2 - τ)) := by linarith
    _ = (1 + 2 / (2 - τ) * pathEnvelopeCoefficient κ ρ τ) * LP := by ring

/-- Exactly when the scalar path transfer preserves the tour factor. -/
theorem path_transfer_eq_tour_iff {κ ρ : ℝ} (hκ : 1 ≤ κ) (hρ : 3 * κ + 2 ≤ ρ) :
    pathTransferFactor κ ρ = ρ ↔
      0 ≤ (ρ - κ) * (ρ - 4 * κ - 5) + 4 * κ + 4 := by
  have ha := (path_denominators hκ hρ).1
  unfold pathTransferFactor pathMeetingFactor
  rw [max_eq_left_iff]
  constructor
  · intro h
    have hdiv : 4 * κ + 5 - ρ ≤ (4 * κ + 4) / (ρ - κ) := by linarith
    have hmul := (le_div_iff₀ ha).mp hdiv
    nlinarith
  · intro h
    have hdiv : 4 * κ + 5 - ρ ≤ (4 * κ + 4) / (ρ - κ) :=
      (le_div_iff₀ ha).mpr (by nlinarith)
    linarith

/-- The general transfer specializes to the stated vertebrate-pair factor. -/
theorem path_transfer_vertebrate_formula (κ η : ℝ) :
    pathTransferFactor κ (3 * κ + η + 2) =
      max (3 * κ + η + 2) (4 * κ + 5 - (4 * κ + 4) / (2 * κ + η + 2)) := by
  unfold pathTransferFactor pathMeetingFactor
  congr 3
  ring

/-- The corresponding threshold in the original vertebrate-pair parameters. -/
theorem path_transfer_vertebrate_eq_tour_iff {κ η : ℝ} (hκ : 1 ≤ κ) (hη : 0 ≤ η) :
    pathTransferFactor κ (3 * κ + η + 2) = 3 * κ + η + 2 ↔
      0 ≤ η ^ 2 + (κ - 1) * η - 2 * (κ + 1) ^ 2 := by
  rw [path_transfer_eq_tour_iff hκ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The scalar factor for the augmentation coefficient used in this paper. -/
theorem path_transfer_factor_two (ρ : ℝ) :
    pathTransferFactor 2 ρ = max ρ (13 - 12 / (ρ - 2)) := by
  norm_num [pathTransferFactor, pathMeetingFactor]

/-- For κ = 2 the threshold is the larger root of ρ² − 15ρ + 38. -/
theorem path_transfer_two_eq_tour_iff {ρ : ℝ} (hρ : 8 ≤ ρ) :
    pathTransferFactor 2 ρ = ρ ↔ (15 + Real.sqrt 73) / 2 ≤ ρ := by
  rw [path_transfer_eq_tour_iff (by norm_num) (by linarith)]
  have hs : (Real.sqrt 73) ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 73 := Real.sqrt_nonneg 73
  constructor
  · intro h
    by_contra hlt
    have hd : 0 < Real.sqrt 73 - (2 * ρ - 15) := by linarith
    have hp : 0 < Real.sqrt 73 + (2 * ρ - 15) := by linarith
    nlinarith [mul_pos hd hp]
  · intro h
    have hd : 0 ≤ 2 * ρ - 15 - Real.sqrt 73 := by linarith
    have hp : 0 ≤ 2 * ρ - 15 + Real.sqrt 73 := by linarith
    nlinarith [mul_nonneg hd hp]

/-- The paper's limiting ratio lies strictly beyond the common-factor threshold. -/
theorem limiting_ratio_gt_path_threshold :
    (15 + Real.sqrt 73) / 2 < limitingRatio := by
  have hs : (7 : ℝ) / 5 < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ht : (23 : ℝ) / 5 < Real.sqrt (15 + 6 * Real.sqrt 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hu : Real.sqrt 73 < 9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [limiting_ratio_formula]
  linarith

/-- Every factor at least the limiting ratio is preserved by the κ = 2 transfer. -/
theorem path_transfer_eq_of_limiting_le {ρ : ℝ} (hρ : limitingRatio ≤ ρ) :
    pathTransferFactor 2 ρ = ρ := by
  have hlim : 10 < limitingRatio := by
    unfold limitingRatio
    linarith [limiting_q_gt_eight]
  exact (path_transfer_two_eq_tour_iff (by linarith)).mpr
    (limiting_ratio_gt_path_threshold.le.trans hρ)

theorem limiting_path_transfer : pathTransferFactor 2 limitingRatio = limitingRatio :=
  path_transfer_eq_of_limiting_le le_rfl

end
end ATSP
