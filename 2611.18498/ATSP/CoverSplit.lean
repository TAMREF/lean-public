import ATSP.CoverCircuits
import ATSP.SplitFlow
import ATSP.GateRounding
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- Each original arc has a labelled copy in each layer. A switch is
labelled by its vertex and its source layer. Forbidden copies get bound
zero in the rounding network. -/
def coverSplit : Network (V × Bool) ((A × Bool) ⊕ (V × Bool)) where
  tail
    | .inl (a, b) => (G.tail a, b)
    | .inr (v, b) => (v, b)
  head
    | .inl (a, b) => (G.head a, b)
    | .inr (v, b) => (v, !b)

section Degrees

variable {R : Type*} [AddCommMonoid R]
variable (z : (A × Bool) ⊕ (V × Bool) → R)

theorem coverSplit_indegree (v : V) (b : Bool) :
    G.coverSplit.indegree z (v, b) =
      G.indegree (fun a => z (.inl (a, b))) v + z (.inr (v, !b)) := by
  cases b <;> unfold indegree <;> rw [Fintype.sum_sum_type] <;>
    simp [coverSplit, Fintype.sum_prod_type, Prod.ext_iff]

theorem coverSplit_outdegree (v : V) (b : Bool) :
    G.coverSplit.outdegree z (v, b) =
      G.outdegree (fun a => z (.inl (a, b))) v + z (.inr (v, b)) := by
  cases b <;> unfold outdegree <;> rw [Fintype.sum_sum_type] <;>
    simp [coverSplit, Fintype.sum_prod_type, Prod.ext_iff]

/-- Suppressing layer switches preserves Eulerian balance. -/
theorem coverSplit_project_balanced (z : (A × Bool) ⊕ (V × Bool) → ℕ)
    (hz : G.coverSplit.Balanced z) :
    G.Balanced (fun a => z (.inl (a, false)) + z (.inl (a, true))) := by
  intro v
  have hl := hz (v, false)
  have hu := hz (v, true)
  rw [G.coverSplit_indegree, G.coverSplit_outdegree] at hl hu
  have hsum (endpoint : A → V) :
      (∑ a, if endpoint a = v then z (.inl (a, false)) + z (.inl (a, true)) else 0) =
        (∑ a, if endpoint a = v then z (.inl (a, false)) else 0) +
          ∑ a, if endpoint a = v then z (.inl (a, true)) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : endpoint a = v <;> simp [ha]
  simp only [indegree, outdegree, Bool.not_false, Bool.not_true] at hl hu ⊢
  rw [hsum, hsum]
  omega

end Degrees

/-- Costs are paid only for original arcs, including signed exterior
arcs. Switches always have zero cost. -/
def coverSplitCost (c : A → ℝ) : (A × Bool) ⊕ (V × Bool) → ℝ
  | .inl (a, _) => c a
  | .inr _ => 0

theorem coverSplit_project_cost (c : A → ℝ) (z : (A × Bool) ⊕ (V × Bool) → ℕ) :
    multisetCost (coverSplitCost (V := V) c) z =
      multisetCost c (fun a => z (.inl (a, false)) + z (.inl (a, true))) := by
  unfold multisetCost cost
  rw [Fintype.sum_sum_type]
  simp [coverSplitCost, Fintype.sum_prod_type, Nat.cast_add, mul_add, add_comm]

/-- The fractional split circulation in the proof of `cov:cover`. -/
noncomputable def coverSplitFlow (x f : A → ℚ) : (A × Bool) ⊕ (V × Bool) → ℚ
  | .inl (a, false) => f a
  | .inl (a, true) => x a - f a
  | .inr (v, true) => max (G.outdegree f v - G.indegree f v) 0
  | .inr (v, false) => max (G.indegree f v - G.outdegree f v) 0

theorem coverSplitFlow_balanced {x f : A → ℚ} (hx : G.Balanced x) :
    G.coverSplit.Balanced (G.coverSplitFlow x f) := by
  rintro ⟨v, b⟩
  rw [G.coverSplit_indegree, G.coverSplit_outdegree]
  have hs (endpoint : A → V) :
      (∑ a, if endpoint a = v then x a - f a else 0) =
        (∑ a, if endpoint a = v then x a else 0) - ∑ a, if endpoint a = v then f a else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : endpoint a = v <;> simp [ha]
  have hi : G.indegree (fun a => x a - f a) v = G.indegree x v - G.indegree f v := hs G.head
  have ho : G.outdegree (fun a => x a - f a) v = G.outdegree x v - G.outdegree f v := hs G.tail
  have heq :
      G.indegree f v + max (G.outdegree f v - G.indegree f v) 0 =
        G.outdegree f v + max (G.indegree f v - G.outdegree f v) 0 := by
    rcases le_total (G.outdegree f v) (G.indegree f v) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  cases b
  · exact heq
  · simp only [coverSplitFlow, Bool.not_true, hi, ho]
    linarith [hx v]

/-- The exact floor and ceiling bounds used in the cover rounding. -/
theorem cover_rounding (rounding : BoundedCirculationRounding)
    (c : A → ℝ) (x : A → ℚ) (hbal : G.Balanced x) (hpos : ∀ a, 0 ≤ x a) :
    ∃ F : A → ℕ, G.Balanced F ∧
      (∀ a, F a ≤ ⌈2 * x a⌉₊) ∧
      (∀ v, ⌊2 * G.indegree x v⌋₊ ≤ G.indegree F v ∧
        G.indegree F v ≤ ⌈2 * G.indegree x v⌉₊) ∧
      multisetCost c F ≤ 2 * cost c (fun a => x a) := by
  let y (a : A) := 2 * x a
  have hdeg (endpoint : A → V) (v : V) :
      (∑ a, if endpoint a = v then y a else 0) =
        2 * ∑ a, if endpoint a = v then x a else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : endpoint a = v <;> simp [ha, y]
  have hin (v : V) : G.indegree y v = 2 * G.indegree x v := hdeg G.head v
  have hout (v : V) : G.outdegree y v = 2 * G.outdegree x v := hdeg G.tail v
  have hn (v : V) : 0 ≤ G.indegree y v := by
    refine Finset.sum_nonneg fun a _ => ?_
    split
    · exact mul_nonneg (by norm_num) (hpos a)
    · exact le_rfl
  obtain ⟨F, hF, ha, hv, hc⟩ := G.round_with_gates rounding c (fun _ => 0) (fun a => ⌈y a⌉₊)
    (fun v => ⌊G.indegree y v⌋₊) (fun v => ⌈G.indegree y v⌉₊) y
    (fun v => by rw [hin, hout, hbal v])
    (fun a => ⟨by simpa [y] using mul_nonneg (show (0 : ℚ) ≤ 2 by norm_num) (hpos a), Nat.le_ceil _⟩)
    (fun v => ⟨Nat.floor_le (hn v), Nat.le_ceil _⟩)
  refine ⟨F, hF, fun a => (ha a).2, ?_, ?_⟩
  · simpa only [hin] using hv
  · have hc' : cost c (fun a => (y a : ℝ)) = 2 * cost c (fun a => x a) := by
      unfold cost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [y, Rat.cast_mul, Rat.cast_ofNat]
      ring
    exact hc.trans_eq hc'

end ATSP.Network

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

noncomputable section
open Classical

/-- Projection forgets the layer while retaining original arc multiplicity. -/
def coverProjection (Y : (A × Bool) ⊕ (V × Bool) → ℕ) : A → ℕ :=
  fun a => Y (.inl (a, false)) + Y (.inl (a, true))

omit [Fintype V] [Fintype A] in
theorem coverSplit_reach_project {Y : (A × Bool) ⊕ (V × Bool) → ℕ} {u v : V × Bool}
    (h : G.coverSplit.directedReach Y u v) :
    G.weakReach (coverProjection Y) u.1 v.1 := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨a, ha, rfl, rfl⟩ := he
    rcases a with ⟨a, b⟩ | ⟨v, b⟩
    · apply ih.trans
      apply Relation.ReflTransGen.single
      refine ⟨a, ?_, Or.inl ⟨rfl, rfl⟩⟩
      cases b <;> simp only [coverProjection] at * <;> omega
    · exact ih

omit [Fintype V] in
theorem coverProjection_indegree (Y : (A × Bool) ⊕ (V × Bool) → ℕ) (v : V) :
    G.indegree (coverProjection Y) v =
      G.indegree (fun a => Y (.inl (a, false))) v +
      G.indegree (fun a => Y (.inl (a, true))) v := by
  unfold indegree coverProjection
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : G.head a = v <;> simp [ha]

/-- The locality and degree arguments for unmodified split circuits.
Any part repaired through an auxiliary will instead use the same
argument on its rounded circuit before the repair. -/
theorem rounded_cover_locality
    {Y : (A × Bool) ⊕ (V × Bool) → ℕ} (hY : G.coverSplit.Balanced Y)
    {B : Set V} (rank : V → ℕ)
    (hup : ∀ v, 0 < Y (.inr (v, false)) → v ∈ B)
    (hupper : ∀ a, 0 < Y (.inl (a, true)) → rank (G.head a) ≤ rank (G.tail a))
    (hacyclic : ∀ a, 0 < Y (.inl (a, false)) →
      ¬ G.directedReach (fun b => Y (.inl (b, false))) (G.head a) (G.tail a)) :
    (∀ a, 0 < coverProjection Y a →
      (∀ w ∈ B, ¬ G.weakReach (coverProjection Y) (G.tail a) w) →
      rank (G.head a) = rank (G.tail a)) ∧
    (∀ v, (∀ w ∈ B, ¬ G.weakReach (coverProjection Y) v w) →
      G.indegree (coverProjection Y) v ≤ G.coverSplit.indegree Y (v, true)) := by
  let F := coverProjection Y
  have no_up_along {u w : V × Bool} (hr : G.coverSplit.directedReach Y u w)
      (hB : ∀ v ∈ B, ¬ G.weakReach F u.1 v) :
      w.2.toNat ≤ u.2.toNat := by
    induction hr with
    | refl => exact le_rfl
    | tail h₁ hstep ih =>
      obtain ⟨a, ha, rfl, rfl⟩ := hstep
      rcases a with ⟨a, b⟩ | ⟨v, b⟩
      · exact ih
      · cases b
        · exact (hB v (hup v ha) (G.coverSplit_reach_project h₁)).elim
        · exact Nat.zero_le _
  have one_layer {u w : V × Bool} (hr : G.coverSplit.directedReach Y u w)
      (hB : ∀ v ∈ B, ¬ G.weakReach F u.1 v) (he : u.2 = w.2) :
      G.directedReach (fun a => Y (.inl (a, u.2))) u.1 w.1 := by
    induction hr with
    | refl => exact .refl
    | tail h₁ hstep ih =>
      obtain ⟨a, ha, rfl, rfl⟩ := hstep
      rcases a with ⟨a, b⟩ | ⟨v, b⟩
      · have heb : u.2 = b := he
        exact .tail (ih heb) ⟨a, by simpa only [heb] using ha, rfl, rfl⟩
      · cases b
        · exact (hB v (hup v ha) (G.coverSplit_reach_project h₁)).elim
        · have hn := no_up_along h₁ hB
          rw [he] at hn
          simp [coverSplit] at hn
  have no_lower (a : A) (hB : ∀ w ∈ B, ¬ G.weakReach F (G.tail a) w) :
      Y (.inl (a, false)) = 0 := by
    by_contra hn
    have hp := Nat.pos_of_ne_zero hn
    have hr := G.coverSplit.integral_arc_return hY hp
    apply hacyclic a hp
    apply one_layer hr _ rfl
    intro w hw hn'
    have hstep : G.weakReach F (G.tail a) (G.head a) :=
      Relation.ReflTransGen.single ⟨a, by dsimp [F, coverProjection]; omega, Or.inl ⟨rfl, rfl⟩⟩
    exact hB w hw (hstep.trans hn')
  constructor
  · intro a ha hB
    have hl := no_lower a hB
    have hu : 0 < Y (.inl (a, true)) := by
      change 0 < Y (.inl (a, false)) + Y (.inl (a, true)) at ha
      omega
    have hr := G.coverSplit.integral_arc_return hY hu
    have hr' := one_layer hr (fun w hw hn =>
      hB w hw ((Relation.ReflTransGen.single ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩).trans hn)) rfl
    exact G.upper_circuit_arc_local hupper hu .refl hr'
  · intro v hB
    have hzero : G.indegree (fun a => Y (.inl (a, false))) v = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases he : G.head a = v
      · rw [if_pos he]
        by_contra hn
        have hp : 0 < Y (.inl (a, false)) := Nat.pos_of_ne_zero hn
        have hstep : G.weakReach F v (G.tail a) := Relation.ReflTransGen.single
          ⟨a, by dsimp [F, coverProjection]; omega, Or.inr ⟨he, rfl⟩⟩
        exact hn (no_lower a (fun w hw hreach => hB w hw (hstep.trans hreach)))
      · simp [he]
    rw [G.coverProjection_indegree, hzero, zero_add, G.coverSplit_indegree]
    exact Nat.le_add_right ..

end
end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A I : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- A forced positive rounded visit must cross the part when the
fractional support inside that part is acyclic. -/
private theorem forced_crossing
    {z : (A × Bool) ⊕ (V × Bool) → ℚ} {Y : (A × Bool) ⊕ (V × Bool) → ℕ}
    (hY : G.coverSplit.Balanced Y)
    (hsupport : ∀ e, 0 < Y e → 0 < z e)
    {W : Set V} (hacyclic : G.coverSplit.CoverAcyclic z (Prod.fst ⁻¹' W))
    {v : V × Bool} (hv : v.1 ∈ W) (hvisit : 0 < G.coverSplit.indegree Y v) :
    0 < G.incoming (coverProjection Y) W := by
  by_contra! hzero
  have no_entry (e : (A × Bool) ⊕ (V × Bool)) (he : 0 < Y e)
      (hh : (G.coverSplit.head e).1 ∈ W) : (G.coverSplit.tail e).1 ∈ W := by
    rcases e with ⟨a, b⟩ | ⟨u, b⟩
    · change G.head a ∈ W at hh
      by_contra ht
      have henter : G.enters W a := ⟨ht, hh⟩
      apply (not_lt_of_ge hzero)
      unfold incoming
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ _, ?_⟩
      rw [if_pos henter]
      unfold coverProjection
      cases b <;> omega
    · exact hh
  have backward {a b : V × Bool} (h : G.coverSplit.directedReach Y a b) :
      b.1 ∈ W → a.1 ∈ W := by
    induction h with
    | refl => exact id
    | tail _ hstep ih =>
      obtain ⟨e, he, rfl, rfl⟩ := hstep
      exact fun hb => ih (no_entry e he hb)
  have inside {a b : V × Bool} (hr : G.coverSplit.directedReach Y a b) (ha : a.1 ∈ W) :
      G.coverSplit.directedReach (G.coverSplit.internalSupport (fun e => z e) (Prod.fst ⁻¹' W)) a b ∧
        b.1 ∈ W := by
    induction hr with
    | refl => exact ⟨.refl, ha⟩
    | tail _ hstep ih =>
      obtain ⟨e, he, rfl, rfl⟩ := hstep
      have hb := backward (G.coverSplit.integral_arc_return hY he) ih.2
      have he' : 0 < (z e : ℝ) := by exact_mod_cast hsupport e he
      exact ⟨.tail ih.1 ⟨e, G.coverSplit.internalSupport_pos.2 ⟨he', ih.2, hb⟩, rfl, rfl⟩, hb⟩
  obtain ⟨e, he, hehead⟩ : ∃ e, 0 < Y e ∧ G.coverSplit.head e = v := by
    by_contra! hn
    have hsum : G.coverSplit.indegree Y v = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases h : G.coverSplit.head a = v
      · have hz := Nat.eq_zero_of_not_pos fun hp => hn a hp h
        simp [h, hz]
      · simp [h]
    omega
  have hv' : (G.coverSplit.head e).1 ∈ W := hehead ▸ hv
  have ht := no_entry e he hv'
  exact hacyclic e (hsupport e he) ht hv' (inside (G.coverSplit.integral_arc_return hY he) hv').1

/-- Complete the rounding and projection in the branch where every part
has a forced visit and no auxiliary is needed. The hypotheses on the
fractional flow are those established by the probe in this branch. -/
theorem cover_without_auxiliaries (rounding : BoundedCirculationRounding)
    (c : A → ℝ) (x : A → ℚ) (rank : V → ℕ) (B Z : Set V) (part : I → Set V)
    (z : (A × Bool) ⊕ (V × Bool) → ℚ) (hbal : G.coverSplit.Balanced z)
    (hz : ∀ e, 0 ≤ z e)
    (hcost : cost (coverSplitCost (V := V) c) (fun e => z e) ≤ cost c (fun a => x a))
    (hup : ∀ v, 0 < z (.inr (v, false)) → v ∈ B)
    (hupper : ∀ a, 0 < z (.inl (a, true)) → rank (G.head a) ≤ rank (G.tail a))
    (hacyc : G.CoverAcyclic (fun a => z (.inl (a, false))) Set.univ)
    (hpart : ∀ i, G.coverSplit.CoverAcyclic z (Prod.fst ⁻¹' part i))
    (hforced : ∀ i, ∃ v : V × Bool, v.1 ∈ part i ∧ 1 / 2 ≤ G.coverSplit.indegree z v)
    (hcap : ∀ v ∈ Z, ∀ b, G.coverSplit.indegree z (v, b) ≤ 1) :
    ∃ F : A → ℕ, G.Balanced F ∧ multisetCost c F ≤ 2 * cost c (fun a => x a) ∧
      (∀ i, 0 < G.incoming F (part i)) ∧
      (∀ a, 0 < F a → (∀ w ∈ B, ¬ G.weakReach F (G.tail a) w) →
        rank (G.head a) = rank (G.tail a)) ∧
      (∀ v ∈ Z, G.indegree F v ≤ 4 ∧
        ((∀ w ∈ B, ¬ G.weakReach F v w) → G.indegree F v ≤ 2)) ∧
      ∃ C : List G.coverSplit.Circuit, F = coverProjection (C.map Circuit.counts).sum := by
  obtain ⟨Y, hY, hyz, hv, hycost⟩ := G.coverSplit.cover_rounding rounding
    (coverSplitCost (V := V) c) z hbal hz
  have hsupport (e) (he : 0 < Y e) : 0 < z e := by
    by_contra! hn
    have hceil : ⌈2 * z e⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
    have h := hyz e
    omega
  have hlower (a) (ha : 0 < Y (.inl (a, false))) :
      ¬ G.directedReach (fun b => Y (.inl (b, false))) (G.head a) (G.tail a) := by
    intro hr
    apply hacyc a (hsupport _ ha) (Set.mem_univ _) (Set.mem_univ _)
    refine Relation.ReflTransGen.mono (fun _ _ ⟨b, hb, hbt, hbh⟩ => ?_) _ _ hr
    have hp : 0 < (z (.inl (b, false)) : ℝ) := by exact_mod_cast hsupport _ hb
    exact ⟨b, G.internalSupport_pos.2 ⟨hp, Set.mem_univ _, Set.mem_univ _⟩, hbt, hbh⟩
  obtain ⟨hlocal, hlocCap⟩ := G.rounded_cover_locality hY rank
    (fun v h => hup v (hsupport _ h)) (fun a h => hupper a (hsupport _ h)) hlower
  have hrounded (v : V) (hv' : v ∈ Z) (b : Bool) : G.coverSplit.indegree Y (v, b) ≤ 2 :=
    (hv (v, b)).2.trans (Nat.ceil_le.mpr (by norm_num; linarith [hcap v hv' b]))
  refine ⟨coverProjection Y, G.coverSplit_project_balanced Y hY, ?_, ?_, hlocal, ?_, ?_⟩
  · change multisetCost c (fun a => Y (.inl (a, false)) + Y (.inl (a, true))) ≤ _
    rw [← coverSplit_project_cost (V := V) c Y]
    linarith
  · intro i
    obtain ⟨v, hmem, hhalf⟩ := hforced i
    have hfloor : 1 ≤ ⌊2 * G.coverSplit.indegree z v⌋₊ :=
      (Nat.one_le_floor_iff _).2 (by linarith)
    exact G.forced_crossing hY hsupport (hpart i) hmem (hfloor.trans (hv v).1)
  · intro v hv'
    refine ⟨?_, fun hd => (hlocCap v hd).trans (hrounded v hv' true)⟩
    have h₀ := hrounded v hv' false
    have h₁ := hrounded v hv' true
    rw [G.coverSplit_indegree] at h₀ h₁
    rw [G.coverProjection_indegree]
    omega
  · obtain ⟨C, hC⟩ := G.coverSplit.integral_circuit_decomposition Y hY
    exact ⟨C, congrArg coverProjection hC⟩

end ATSP.Network
