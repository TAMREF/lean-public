import ATSP.CoverRestore
import ATSP.Cover

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {U E I : Type} (K : Network U E)

/-- A selected boundary endpoint is moved to the corresponding
auxiliary copy. The edge label retains both flags and the old label. -/
def reroutedEndpoint (owner : U → Option (I × Bool)) (v : U) (flag : Bool) :
    U ⊕ (I × Bool) :=
  if flag then (owner v).elim (.inl v) Sum.inr else .inl v

def coverRerouted (owner : U → Option (I × Bool)) :
    Network (U ⊕ (I × Bool)) ((E × Bool × Bool) ⊕ I) where
  tail
    | .inl (e, t, _) => reroutedEndpoint owner (K.tail e) t
    | .inr i => .inr (i, true)
  head
    | .inl (e, _, h) => reroutedEndpoint owner (K.head e) h
    | .inr i => .inr (i, false)


theorem reroutedEndpoint_old {owner : U → Option (I × Bool)} {v u : U} {flag : Bool}
    (h : reroutedEndpoint owner v flag = .inl u) : v = u := by
  cases flag
  · exact Sum.inl.inj h
  · cases he : owner v with
    | none => simpa [reroutedEndpoint, he] using h
    | some p => simp [reroutedEndpoint, he] at h

theorem reroutedEndpoint_aux {owner : U → Option (I × Bool)} {v : U} {i : I} {b flag : Bool}
    (h : reroutedEndpoint owner v flag = .inr (i, b)) : owner v = some (i, b) := by
  cases flag
  · cases h
  · cases he : owner v with
    | none => simp [reroutedEndpoint, he] at h
    | some p => simpa [reroutedEndpoint, he] using h

/-- Choose the overlap of the selected endpoints to be the smaller
marginal. This realizes the four classes even for an arc shared by
two repairs. -/
def endpointSplit (m t h : ℚ) : Bool → Bool → ℚ
  | true, true => min t h
  | true, false => t - min t h
  | false, true => h - min t h
  | false, false => m - t - h + min t h

theorem endpointSplit_nonneg {m t h : ℚ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (htm : t ≤ m) (hhm : h ≤ m) (b₁ b₂ : Bool) : 0 ≤ endpointSplit m t h b₁ b₂ := by
  cases b₁ <;> cases b₂
  · rcases le_total t h with he | he
    · simp only [endpointSplit, min_eq_left he]
      linarith
    · simp only [endpointSplit, min_eq_right he]
      linarith
  · exact sub_nonneg.mpr (min_le_right ..)
  · exact sub_nonneg.mpr (min_le_left ..)
  · exact le_min ht hh

/-- The flow on the redirected network, with only downward switches
at the auxiliary copies. -/
def coverReroutedFlow (M T H : E → ℚ) (down : I → ℚ) : ((E × Bool × Bool) ⊕ I) → ℚ
  | .inl (e, t, h) => endpointSplit (M e) (T e) (H e) t h
  | .inr i => down i

def coverReroutedCost (c tailPrice headPrice : E → ℝ) : ((E × Bool × Bool) ⊕ I) → ℝ
  | .inl (e, t, h) => c e + (if t then tailPrice e else 0) + (if h then headPrice e else 0)
  | .inr _ => 0

section Balance
variable [Fintype E] [Fintype I]
variable (owner : U → Option (I × Bool)) (M T H : E → ℚ) (down : I → ℚ)

omit [Fintype E] [Fintype I] in
private theorem redirected_head_mass (v : U ⊕ (I × Bool)) (e : E) :
    (∑ t : Bool, ∑ h : Bool, if reroutedEndpoint owner (K.head e) h = v then
      endpointSplit (M e) (T e) (H e) t h else 0) =
      (if Sum.inl (K.head e) = v then M e - H e else 0) +
        (if reroutedEndpoint owner (K.head e) true = v then H e else 0) := by
  simp only [Fintype.sum_bool, endpointSplit, reroutedEndpoint, Bool.false_eq_true, if_false]
  generalize Sum.inl (K.head e) = old
  generalize (owner (K.head e)).elim old Sum.inr = new
  by_cases h₁ : old = v <;> by_cases h₂ : new = v <;> simp [h₁, h₂]
  all_goals ring

omit [Fintype E] [Fintype I] in
private theorem redirected_tail_mass (v : U ⊕ (I × Bool)) (e : E) :
    (∑ t : Bool, ∑ h : Bool, if reroutedEndpoint owner (K.tail e) t = v then
      endpointSplit (M e) (T e) (H e) t h else 0) =
      (if Sum.inl (K.tail e) = v then M e - T e else 0) +
        (if reroutedEndpoint owner (K.tail e) true = v then T e else 0) := by
  simp only [Fintype.sum_bool, endpointSplit, reroutedEndpoint, Bool.false_eq_true, if_false]
  generalize Sum.inl (K.tail e) = old
  generalize (owner (K.tail e)).elim old Sum.inr = new
  by_cases h₁ : old = v <;> by_cases h₂ : new = v <;> simp [h₁, h₂]

theorem coverRerouted_old_indegree (u : U)
    (howner : ∀ e, owner (K.head e) = none → H e = 0) :
    (K.coverRerouted owner).indegree (coverReroutedFlow M T H down) (.inl u) =
      K.indegree (fun e => M e - H e) u := by
  classical
  unfold indegree
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, coverRerouted, coverReroutedFlow, Sum.inr_ne_inl, if_false,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [K.redirected_head_mass owner M T H]
  have hzero : (if reroutedEndpoint owner (K.head e) true = Sum.inl u then H e else 0) = 0 := by
    cases he : owner (K.head e) with
    | none => simp [howner e he]
    | some j => simp [reroutedEndpoint, he]
  rw [hzero, add_zero]
  simp

theorem coverRerouted_old_outdegree (u : U)
    (towner : ∀ e, owner (K.tail e) = none → T e = 0) :
    (K.coverRerouted owner).outdegree (coverReroutedFlow M T H down) (.inl u) =
      K.outdegree (fun e => M e - T e) u := by
  classical
  unfold outdegree
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, coverRerouted, coverReroutedFlow, Sum.inr_ne_inl, if_false,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [K.redirected_tail_mass owner M T H]
  have hzero : (if reroutedEndpoint owner (K.tail e) true = Sum.inl u then T e else 0) = 0 := by
    cases he : owner (K.tail e) with
    | none => simp [towner e he]
    | some j => simp [reroutedEndpoint, he]
  rw [hzero, add_zero]
  simp

theorem coverRerouted_aux_indegree (i : I) (b : Bool) :
    (K.coverRerouted owner).indegree (coverReroutedFlow M T H down) (.inr (i, b)) =
      (∑ e, if owner (K.head e) = some (i, b) then H e else 0) +
        if b = false then down i else 0 := by
  classical
  unfold indegree
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, coverRerouted, coverReroutedFlow]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [K.redirected_head_mass owner M T H]
    cases h : owner (K.head e) <;> simp [reroutedEndpoint, h]
  · cases b
    · simp [Prod.ext_iff]
    · simp [Prod.ext_iff]

theorem coverRerouted_aux_outdegree (i : I) (b : Bool) :
    (K.coverRerouted owner).outdegree (coverReroutedFlow M T H down) (.inr (i, b)) =
      (∑ e, if owner (K.tail e) = some (i, b) then T e else 0) +
        if b = true then down i else 0 := by
  classical
  unfold outdegree
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, coverRerouted, coverReroutedFlow]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [K.redirected_tail_mass owner M T H]
    cases h : owner (K.tail e) <;> simp [reroutedEndpoint, h]
  · cases b
    · simp [Prod.ext_iff]
    · simp [Prod.ext_iff]

/-- Rerouting preserves balance at the old vertices after subtracting
the selected walks. At the auxiliary, the only remaining difference
between the copies is exactly the downward flow. -/
theorem coverRerouted_balanced
    (howner : ∀ e, owner (K.head e) = none → H e = 0)
    (towner : ∀ e, owner (K.tail e) = none → T e = 0)
    (hOld : ∀ u, K.indegree (fun e => M e - H e) u = K.outdegree (fun e => M e - T e) u)
    (hAux : ∀ i b, (∑ e, if owner (K.head e) = some (i, b) then H e else 0) +
        (if b = false then down i else 0) =
      (∑ e, if owner (K.tail e) = some (i, b) then T e else 0) +
        if b = true then down i else 0) :
    (K.coverRerouted owner).Balanced (coverReroutedFlow M T H down) := by
  rintro (u | ⟨i, b⟩)
  · rw [K.coverRerouted_old_indegree owner M T H down u howner,
      K.coverRerouted_old_outdegree owner M T H down u towner]
    exact hOld u
  · rw [K.coverRerouted_aux_indegree, K.coverRerouted_aux_outdegree]
    exact hAux i b

/-- The modified fractional objective charges each flagged endpoint
exactly once, including when an original arc is flagged at both ends. -/
theorem coverRerouted_fractional_cost (c tailPrice headPrice : E → ℝ) :
    cost (coverReroutedCost (I := I) c tailPrice headPrice)
      (fun e => (coverReroutedFlow M T H down e : ℝ)) =
      cost c (fun e => (M e : ℝ)) +
        cost tailPrice (fun e => (T e : ℝ)) +
        cost headPrice (fun e => (H e : ℝ)) := by
  unfold cost
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coverReroutedCost, coverReroutedFlow,
    zero_mul, Finset.sum_const_zero, add_zero, if_true, Bool.false_eq_true, if_false]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [endpointSplit, Rat.cast_sub, Rat.cast_add]
  ring

end Balance
end ATSP.Network
