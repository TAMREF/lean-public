import GroupSteiner.EntropyExchange.Entropy

/-! Lower-bounding the information gained from a common choice.
We prove the data-processing estimate directly with finite cross-entropy
inequalities, using a two-valued change of weights on the selected event. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

variable {ι α γ Ω : Type*} [Fintype ι] [Nonempty ι]

/-- Equality of mean laws, tested against an arbitrary function of the outcome. -/
structure MeanLaw (P : Law Ω) (X : ι → α) (Y : Ω → ι → α) : Prop where
  old : ∀ ω ∈ P.support, ∀ i, Y ω i ∈ values X
  test : ∀ f : α → ℝ, P.avg (fun ω => (rows ι).avg (fun i => f (Y ω i))) =
    (rows ι).avg (fun i => f (X i))

variable {P : Law Ω} {X : ι → α} {Y : Ω → ι → α}

theorem MeanLaw.map (h : MeanLaw P X Y) (g : α → γ) :
    MeanLaw P (fun i => g (X i)) (fun ω i => g (Y ω i)) := by
  refine ⟨?_, fun f => h.test (fun a => f (g a))⟩
  intro ω hω i
  obtain ⟨j,hj⟩ := mem_values.mp (h.old ω hω i)
  exact mem_values.mpr ⟨j,congrArg g hj⟩

def eventMass (X : ι → α) (E : α → Prop) : ℝ :=
  (rows ι).prob (fun i => E (X i))

theorem eventMass_nonneg (X : ι → α) (E : α → Prop) : 0 ≤ eventMass X E :=
  Law.prob_nonneg _ _

theorem MeanLaw.event (h : MeanLaw P X Y) (E : α → Prop) :
    P.avg (fun ω => eventMass (Y ω) E) = eventMass X E :=
  h.test (fun a => if E a then 1 else 0)

theorem entropy_tilt {U : ι → α} (ho : ∀ i, U i ∈ values X)
    (E : α → Prop) {c : ℝ} (hc : 0 < c) :
    entropy U ≤ (rows ι).avg (fun i => -lg (freq X (U i))) -
      eventMass U E * lg c + ((c - 1) * eventMass X E) * lg (Real.exp 1) := by
  let q : α → ℝ := fun a => freq X a * (if E a then c else 1)
  have hq : ∀ a ∈ values X, 0 < q a := by
    intro a ha
    exact mul_pos (freq_pos ha) (by split <;> positivity)
  have ht := entropy_bound ho q hq
  have hu : (rows ι).avg (fun i => -lg (q (U i))) =
      (rows ι).avg (fun i => -lg (freq X (U i))) - eventMass U E * lg c := by
    rw [eventMass, Law.prob, ← Law.mul_right, ← Law.sub]
    apply Law.congr
    intro i _
    by_cases hi : E (U i)
    · simp [q, hi, lg_mul (freq_pos (ho i)).ne' hc.ne', sub_eq_add_neg, add_comm]
    · simp [q, hi]
  have hsum : ∑ a ∈ values X, q a = 1 + (c-1) * eventMass X E := by
    unfold q
    rw [sum_freq (in_values X) (fun a => if E a then c else 1),
      Law.avg_ite, eventMass]
    ring
  rw [hu, hsum, add_sub_cancel_left] at ht
  exact ht

theorem MeanLaw.tilt (h : MeanLaw P X Y) (E : α → Prop) (C : Ω → ℝ)
    (hc : ∀ ω ∈ P.support, 0 < C ω) :
    P.avg (fun ω => eventMass (Y ω) E * lg (C ω)) -
        (P.avg C - 1) * eventMass X E * lg (Real.exp 1) ≤
      entropy X - P.avg (fun ω => entropy (Y ω)) := by
  have hu := P.mono (fun ω hω => entropy_tilt (h.old ω hω) E (hc ω hω))
  rw [P.add, P.sub, h.test (fun a => -lg (freq X a)), P.mul_right,
    P.mul_right, P.sub, P.const] at hu
  unfold entropy at hu ⊢
  linarith

theorem MeanLaw.entropy (h : MeanLaw P X Y) :
    P.avg (fun ω => GroupSteiner.entropy (Y ω)) ≤ GroupSteiner.entropy X := by
  have he := h.tilt (fun _ => True) (fun _ => 1) (fun _ _ => zero_lt_one)
  simpa [sub_nonneg] using he

def jointMass (P : Law Ω) (Y : Ω → ι → α) (E : α → Prop) (B : Ω → Prop) : ℝ :=
  P.avg (fun ω => if B ω then eventMass (Y ω) E else 0)

theorem jointMass_le (h : MeanLaw P X Y) (E : α → Prop) (B : Ω → Prop) :
    jointMass P Y E B ≤ eventMass X E := by
  rw [← h.event E]
  apply P.mono
  intro ω _
  split
  · exact le_rfl
  · exact eventMass_nonneg _ _

theorem MeanLaw.two_point (h : MeanLaw P X Y) (E : α → Prop) (B : Ω → Prop)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    jointMass P Y E B * lg c + (eventMass X E - jointMass P Y E B) * lg d -
      (P.prob B * c + (1 - P.prob B) * d - 1) * eventMass X E * lg (Real.exp 1)
      ≤ GroupSteiner.entropy X - P.avg (fun ω => GroupSteiner.entropy (Y ω)) := by
  have he := h.tilt E (fun ω => if B ω then c else d) (by intro ω _; split <;> assumption)
  rw [P.avg_ite] at he
  refine le_trans (le_of_eq ?_) he
  refine congrArg (· - _) ?_
  rw [← h.event E, jointMass, ← P.sub, ← P.mul_right, ← P.mul_right, ← P.add]
  apply P.congr
  intro ω _
  split <;> ring

/-- A convenient finite form of data processing for the events E and B.
The extreme case β=1 is included even if it occurs in every affected bucket. -/
theorem MeanLaw.binary (h : MeanLaw P X Y) (E : α → Prop) (B : Ω → Prop)
    {β δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) (hb : δ ≤ β) (hb1 : β ≤ 1)
    (he : P.prob B = δ) (hj : eventMass X E * β ≤ jointMass P Y E B) :
    eventMass X E * binaryKL β δ ≤
      GroupSteiner.entropy X - P.avg (fun ω => GroupSteiner.entropy (Y ω)) := by
  have hp := eventMass_nonneg X E
  have hd' : 0 < 1 - δ := sub_pos.mpr hd1
  have hc := div_pos (hd.trans_le hb) hd
  rcases hb1.eq_or_lt with h1|h1
  · subst β
    rw [mul_one] at hj
    have hh := le_antisymm (jointMass_le h E B) hj
    let A := GroupSteiner.entropy X - P.avg (fun ω => GroupSteiner.entropy (Y ω))
    let r := eventMass X E * lg (1 / δ)
    let k := (1-δ) * eventMass X E * lg (Real.exp 1)
    have hk : 0 ≤ k := mul_nonneg (mul_nonneg hd'.le hp) lg_e_pos.le
    have hh' : ∀ d : ℝ, 0 < d → r - k * d ≤ A := by
      intro d hdp
      have hh0 := h.two_point E B hc hdp
      rw [hh, he, mul_one_div, div_self hd.ne', sub_self, zero_mul, add_zero] at hh0
      unfold r k A
      linarith
    simp only [binaryKL, sub_self, zero_mul, one_mul, add_zero]
    change r ≤ A
    by_contra! hbad
    have hk' : 0 < k+1 := by linarith
    have hm := hh' ((r-A)/(k+1)) (div_pos (by linarith) hk')
    have hh2 : r - A ≤ k * ((r-A)/(k+1)) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ hk'] at hh2
    linarith
  · have hd2 := div_pos (sub_pos.mpr h1) hd'
    have hh := h.two_point E B hc hd2
    rw [he, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd'.ne'] at hh
    have hlog := lg_mono hd2 (show (1-β)/(1-δ) ≤ β/δ by
      rw [div_le_div_iff₀ hd' hd]; linarith)
    have hm := mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hlog)
    unfold binaryKL
    linarith

end GroupSteiner
