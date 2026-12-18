import ATSP.CoverReroute

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {U E I : Type} [Fintype E] [Fintype I] (K : Network U E)

private theorem integral_aux_in (owner : U → Option (I × Bool))
    (Y : (E × Bool × Bool) ⊕ I → ℕ) (i : I) (b : Bool) :
    (K.coverRerouted owner).indegree Y (.inr (i, b)) =
      (∑ e : E × Bool × Bool, if (K.coverRerouted owner).head (.inl e) = .inr (i, b)
        then Y (.inl e) else 0) + (if b = false then Y (.inr i) else 0) := by
  classical
  unfold indegree
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) ?_
  · split <;> simp_all
  · cases b <;> simp [coverRerouted, Prod.ext_iff]

private theorem integral_aux_out (owner : U → Option (I × Bool))
    (Y : (E × Bool × Bool) ⊕ I → ℕ) (i : I) (b : Bool) :
    (K.coverRerouted owner).outdegree Y (.inr (i, b)) =
      (∑ e : E × Bool × Bool, if (K.coverRerouted owner).tail (.inl e) = .inr (i, b)
        then Y (.inl e) else 0) + (if b = true then Y (.inr i) else 0) := by
  classical
  unfold outdegree
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) ?_
  · split <;> simp_all
  · cases b <;> simp [coverRerouted, Prod.ext_iff]

def IntegralAuxiliaryPort (Y : (E × Bool × Bool) ⊕ I → ℕ)
    (endpt : (E × Bool × Bool) → U ⊕ (I × Bool)) (i : I) (e : E × Bool × Bool) : Prop :=
  (0 < Y (.inl e) ∧ ∃ b, endpt e = .inr (i, b)) ∧
  (∀ a, (0 < Y (.inl a) ∧ ∃ b, endpt a = .inr (i, b)) → a = e) ∧
  Y (.inl e) = 1

/-- The ordinary gates force a single original entering and leaving
occurrence, across both layers. This derives the concrete entry and
exit labels of each auxiliary in the rounded circulation. -/
theorem rounded_auxiliary_ports (owner : U → Option (I × Bool))
    (Y : (E × Bool × Bool) ⊕ I → ℕ) (i : I)
    (hbal : (K.coverRerouted owner).Balanced Y)
    (hgate :
      ((K.coverRerouted owner).indegree Y (.inr (i, true)) = 1 ∧
        ∀ e : E × Bool × Bool, (K.coverRerouted owner).head (.inl e) = .inr (i, false) →
          Y (.inl e) = 0) ∨
      ((K.coverRerouted owner).indegree Y (.inr (i, false)) = 1 ∧
        ∀ e : E × Bool × Bool, (K.coverRerouted owner).tail (.inl e) = .inr (i, true) →
          Y (.inl e) = 0)) :
    (∃ e, IntegralAuxiliaryPort Y (fun a => (K.coverRerouted owner).head (.inl a)) i e) ∧
    (∃ e, IntegralAuxiliaryPort Y (fun a => (K.coverRerouted owner).tail (.inl a)) i e) := by
  classical
  let G := K.coverRerouted owner
  let enter (b : Bool) := ∑ e : E × Bool × Bool, if G.head (.inl e) = .inr (i, b)
    then Y (.inl e) else 0
  let leave (b : Bool) := ∑ e : E × Bool × Bool, if G.tail (.inl e) = .inr (i, b)
    then Y (.inl e) else 0
  have hin (b : Bool) : G.indegree Y (.inr (i, b)) =
      enter b + if b = false then Y (.inr i) else 0 := K.integral_aux_in owner Y i b
  have hout (b : Bool) : G.outdegree Y (.inr (i, b)) =
      leave b + if b = true then Y (.inr i) else 0 := K.integral_aux_out owner Y i b
  have hU : enter true = leave true + Y (.inr i) := by
    have h := hbal (.inr (i, true))
    change G.indegree Y (.inr (i, true)) = G.outdegree Y (.inr (i, true)) at h
    rw [hin, hout] at h
    simpa using h
  have hL : enter false + Y (.inr i) = leave false := by
    have h := hbal (.inr (i, false))
    change G.indegree Y (.inr (i, false)) = G.outdegree Y (.inr (i, false)) at h
    rw [hin, hout] at h
    simpa using h
  let visit : AuxiliaryVisit := ⟨enter true, enter false, leave true, leave false,
    Y (.inr i), hU, hL⟩
  have hmass : enter true + enter false = 1 ∧ leave true + leave false = 1 := by
    rcases hgate with ⟨hg, hz⟩ | ⟨hg, hz⟩
    · have h₀ : enter false = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        split
        · exact hz e (by assumption)
        · rfl
      have h₁ : enter true = 1 := by
        change G.indegree Y (.inr (i, true)) = 1 at hg
        rw [hin] at hg
        simpa using hg
      exact visit.upper_gate h₀ h₁
    · have h₀ : leave true = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        split
        · exact hz e (by assumption)
        · rfl
      have h₁ : leave false = 1 := by
        change G.indegree Y (.inr (i, false)) = 1 at hg
        rw [hin] at hg
        simpa only [ite_true, hL] using hg
      exact visit.lower_gate h₀ h₁
  have unique (endpt : (E × Bool × Bool) → U ⊕ (I × Bool))
      (h : (∑ e, if endpt e = .inr (i, true) then Y (.inl e) else 0) +
          (∑ e, if endpt e = .inr (i, false) then Y (.inl e) else 0) = 1) :
      ∃ e, IntegralAuxiliaryPort Y endpt i e := by
    let val (e : E × Bool × Bool) := if ∃ b, endpt e = .inr (i, b) then Y (.inl e) else 0
    have hsum : ∑ e, val e = 1 := by
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases he : endpt e with
      | inl u => simp [val, he]
      | inr p =>
        obtain ⟨j, b⟩ := p
        by_cases hj : j = i
        · subst j
          cases b <;> simp [val, he, Prod.ext_iff]
        · simp [val, he, Prod.ext_iff, hj]
    have hne : ∑ e, val e ≠ 0 := hsum.trans_ne (by decide)
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have he' : ∃ b, endpt e = .inr (i, b) := by
      by_contra hn
      exact he (if_neg hn)
    have hpos : 0 < Y (.inl e) := by
      have hp := Nat.pos_of_ne_zero he
      rwa [show val e = Y (.inl e) from if_pos he'] at hp
    refine ⟨e, ⟨hpos, he'⟩, fun a ha => ?_, ?_⟩
    · by_contra hne'
      have hle : val a + val e ≤ 1 := by
        calc
          _ = ∑ b ∈ {a, e}, val b := (Finset.sum_pair hne').symm
          _ ≤ ∑ b, val b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
          _ = 1 := hsum
      simp only [val, if_pos he', if_pos ha.2] at hle
      omega
    · have h := Finset.single_le_sum (f := val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      rw [hsum] at h
      change (if ∃ b, endpt e = .inr (i, b) then Y (.inl e) else 0) ≤ 1 at h
      rw [if_pos he'] at h
      omega
  exact ⟨unique (fun e => G.head (.inl e)) hmass.1,
    unique (fun e => G.tail (.inl e)) hmass.2⟩


/-- Round the entire redirected circulation at once. An exact
half-unit gate gives one positive entry and exit at every auxiliary. -/
theorem round_cover_auxiliaries [Fintype U] (rounding : BoundedCirculationRounding)
    (owner : U → Option (I × Bool)) (x : (E × Bool × Bool) ⊕ I → ℚ)
    (c : (E × Bool × Bool) ⊕ I → ℝ)
    (hbal : (K.coverRerouted owner).Balanced x) (hpos : ∀ e, 0 ≤ x e)
    (hgate : ∀ i,
      ((K.coverRerouted owner).indegree x (.inr (i, true)) = 1 / 2 ∧
        ∀ e : E × Bool × Bool, (K.coverRerouted owner).head (.inl e) = .inr (i, false) →
          x (.inl e) = 0) ∨
      ((K.coverRerouted owner).indegree x (.inr (i, false)) = 1 / 2 ∧
        ∀ e : E × Bool × Bool, (K.coverRerouted owner).tail (.inl e) = .inr (i, true) →
          x (.inl e) = 0)) :
    ∃ Y : (E × Bool × Bool) ⊕ I → ℕ,
      (K.coverRerouted owner).Balanced Y ∧
      (∀ e, x e = 0 → Y e = 0) ∧
      (∀ v, ⌊2 * (K.coverRerouted owner).indegree x v⌋₊ ≤ (K.coverRerouted owner).indegree Y v ∧
        (K.coverRerouted owner).indegree Y v ≤ ⌈2 * (K.coverRerouted owner).indegree x v⌉₊) ∧
      multisetCost c Y ≤ 2 * cost c (fun e => (x e : ℝ)) ∧
      ∀ i,
        (∃ e, IntegralAuxiliaryPort Y (fun a => (K.coverRerouted owner).head (.inl a)) i e) ∧
        (∃ e, IntegralAuxiliaryPort Y (fun a => (K.coverRerouted owner).tail (.inl a)) i e) := by
  obtain ⟨Y, hY, hArc, hDeg, hCost⟩ := (K.coverRerouted owner).cover_rounding rounding c x hbal hpos
  have hZero (e) (he : x e = 0) : Y e = 0 := by
    have h := hArc e
    simpa [he] using h
  have hOne (v) (he : (K.coverRerouted owner).indegree x v = 1 / 2) :
      (K.coverRerouted owner).indegree Y v = 1 := by
    have h := hDeg v
    rw [he, show (2 : ℚ) * (1 / 2) = 1 by norm_num, Nat.floor_one, Nat.ceil_one] at h
    exact le_antisymm h.2 h.1
  refine ⟨Y, hY, hZero, hDeg, hCost, fun i => ?_⟩
  apply K.rounded_auxiliary_ports owner Y i hY
  rcases hgate i with ⟨h, hz⟩ | ⟨h, hz⟩
  · exact Or.inl ⟨hOne _ h, fun e he => hZero _ (hz e he)⟩
  · exact Or.inr ⟨hOne _ h, fun e he => hZero _ (hz e he)⟩

end ATSP.Network
