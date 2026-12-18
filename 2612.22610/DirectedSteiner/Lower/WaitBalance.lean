import DirectedSteiner.Lower.WaitSums

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow.Early
open Matrix

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {X T : Type} [Fintype X] (G : Layered X Empty) (t : T ↪ X)

omit [Fintype X] in
private theorem shift [Fintype T] (v : V G) (i : T) (a o b : ℝ)
    (h : o - b - (if v.1 = G.root then a else 0) + (if v.1 = t i then a else 0) = 0) :
    ((if v = orig G v.1 then o else 0) +
      (if G.rank v.1 ≤ v.2.val ∧ v.2.val < G.height ∧
        (∀ j, some i = some j → v.1 = t j) then a else 0)) -
    ((if v = orig G v.1 then b else 0) +
      (if G.rank v.1 < v.2.val ∧ (∀ j, some i = some j → v.1 = t j) then a else 0)) -
    (if v = (network G t).root then a else 0) +
    (if v = (network G t).term i then a else 0) = 0 := by
  have ho : v = orig G v.1 ↔ G.rank v.1 = v.2.val := by
    exact ⟨fun hv => (congrArg (fun x : V G => x.2.val) hv).symm,
      fun hv => Prod.ext rfl (Fin.ext hv.symm)⟩
  have hr : v = (network G t).root ↔ G.rank v.1 = v.2.val ∧ v.1 = G.root := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨he,hr⟩
      exact (ho.mpr he).trans (congrArg (orig G) hr)
  have ht : v = (network G t).term i ↔ v.2.val = G.height ∧ v.1 = t i :=
    ⟨fun hv => ⟨congrArg (fun x : V G => x.2.val) hv, congrArg Prod.fst hv⟩,
      fun hv => Prod.ext hv.2 (Fin.ext hv.1)⟩
  have hi : (∀ j, some i = some j → v.1 = t j) ↔ v.1 = t i := by simp
  simp only [ho,hr,ht,hi]
  rcases lt_trichotomy (G.rank v.1) v.2.val with hx | hx | hx
  · rcases (Nat.le_of_lt_succ v.2.isLt).lt_or_eq with hl | hl
    · simp [hx,hx.ne,hx.le,hl,hl.ne]
    · rw [hl] at hx
      simp [hx,hx.ne,hl]
  · rcases (Nat.le_of_lt_succ v.2.isLt).lt_or_eq with hl | hl
    · simp only [hx, le_refl, lt_irrefl, hl, hl.ne, ite_true, false_and, true_and, ite_false]
      linarith only [h]
    · simpa only [hx, hl, lt_irrefl, ite_true, false_and, true_and, and_false, ite_false,
        add_zero] using h
  · have hl := hx.trans_le (G.last _)
    simp [hx.ne',hx.not_ge,hx.not_gt,hl.ne]

private theorem old_balance (a : Option (Var X T) → ℝ) (ha : ∀ r, 0 ≤ rows G t a r)
    (i : T) (x : X) :
    (∑ e ∈ outgoing G x, a (some (some i,e))) -
      (∑ e ∈ incoming G x, a (some (some i,e))) -
      (if x = G.root then a none else 0) + (if x = t i then a none else 0) = 0 := by
  have hp := ha (.inr (.inr (.inr (.inr (true,i,x)))))
  have hn := ha (.inr (.inr (.inr (.inr (false,i,x)))))
  simp only [rows, Bool.false_eq_true, ite_false, neg_nonneg] at hn
  exact le_antisymm hn hp

omit [Fintype X] in
private theorem shift_indegree [Fintype T] (v : V G) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ a - b) :
    0 ≤ a - ((if v = orig G v.1 then b else 0) +
      (if G.rank v.1 < v.2.val ∧ (∀ j, (none : Option T) = some j → v.1 = t j) then a else 0)) := by
  by_cases he : v = orig G v.1
  · have hn : ¬ G.rank v.1 < v.2.val :=
      not_lt.mpr (le_of_eq (congrArg (fun x : V G => x.2.val) he))
    rw [ite_eq_left he, ite_eq_right (not_and.mpr fun h' => (hn h').elim), add_zero]
    exact hb
  · rw [ite_eq_right he, zero_add]
    split <;> simp [ha]

private theorem shift_bounds [Fintype T] (a : Option (Var X T) → ℝ) (ha : ∀ r, 0 ≤ rows G t a r)
    (pos : Bool) (i : Option T) (e : V G × V G) :
    0 ≤ affine (network G t) (extendRow G t a) (.inr (.inl (pos,i,e))) := by
  have hn : 0 ≤ a none := ha (.inl ())
  have h := ha (.inr (.inl (pos,i,e.1.1,e.2.1)))
  simp only [rows] at h
  simp only [affine, extendRow]
  by_cases he : e = arc G (e.1.1,e.2.1)
  · simp only [ite_eq_left he]
    exact h
  · simp only [ite_eq_right he]
    split_ifs <;> simp [hn]

private theorem shift_compare [Fintype T] (a : Option (Var X T) → ℝ) (ha : ∀ r, 0 ≤ rows G t a r)
    (i : T) (e : V G × V G) :
    0 ≤ affine (network G t) (extendRow G t a) (.inr (.inr (.inl (i,e)))) := by
  have hn : 0 ≤ a none := ha (.inl ())
  have h := ha (.inr (.inr (.inl (i,e.1.1,e.2.1))))
  simp only [rows] at h
  simp only [affine, extendRow]
  by_cases he : e = arc G (e.1.1,e.2.1)
  · simp only [ite_eq_left he]
    exact h
  · simp only [ite_eq_right he]
    simp
    split <;> simp [hn]

theorem extend_feasible (a : Option (Var X T) → ℝ) (ha : ∀ r, 0 ≤ rows G t a r)
    (r : Row (V G) T) : 0 ≤ affine (network G t) (@extendRow X T (Fintype.ofInjective t t.injective) G t a) r := by
  let _ : Fintype T := Fintype.ofInjective t t.injective
  change 0 ≤ affine (network G t) (extendRow G t a) r
  rcases r with _ | (⟨pos,i,e⟩ | (⟨i,e⟩ | (v | ⟨pos,i,v⟩)))
  · exact ha (.inl ())
  · exact shift_bounds G t a ha pos i e
  · exact shift_compare G t a ha i e
  · rw [affine, sum_incoming]
    exact shift_indegree G t v _ _ (ha (.inl ())) (ha (.inr (.inr (.inr (.inl v.1)))))
  · rw [affine, sum_outgoing, sum_incoming]
    have h := shift G t v i (a none) _ _ (old_balance G t a ha i v.1)
    have hn : extendRow G t a none = a none := rfl
    simp only [hn,h,neg_zero,ite_self,le_refl]

end DirectedSteiner.Lower.Flow.Early
