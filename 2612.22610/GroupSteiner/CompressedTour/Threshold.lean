import GroupSteiner.CompressedTour.Reveal

/-! Threshold charging. The invariant keeps s+h fixed on a doubling
because (s-h)+2h = s+h. Each requested adjacent step needs at most
four times the larger of its two description lengths. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour.Chart
open Search

variable {V G : Type} [Fintype V] [DecidableEq G] {X : Space V} {C : Layout}
    {d h i j s : ℕ} {u : V} (z : Chart X C d u) (T : ℕ → Finset G) (child : Next X C d G)

def step (l : ℕ) (hl : l ≤ C.P.q) :=
  (z.gap (Nat.lt_succ_self l) (by omega : l+1 ≤ C.P.q+2)).block

def Ready (i j s h : ℕ) :=
  ∀ l, i ≤ l → l < j → (T l).Nonempty →
    1 ≤ l ∧ ∃ hl : l ≤ C.P.q, h ≤ 2*z.pair l ∧ 4*z.pair l ≤ s+h ∧
      ∀ t, s+h ≤ t+4*z.pair l → (child t (z.step l hl)).family.can (T l)

theorem threshold (hij : i < j) (hj : j ≤ C.P.q+2) (hh : C.P.p ≤ h)
    (hr : z.Ready T child i j s h) :
    (stage u child s h hh (z.gap hij hj)).family.can (slice T i j) := by
  induction s using Nat.strong_induction_on generalizing h i j with
  | ind s ih =>
    rw [stage]
    split
    · rename_i hs
      apply Problem.node_iff.mpr
      apply z.chain T hij hj
      intro a b ha hab hb hva hvb hide
      let g := z.gap hij hj
      have ho : (z.pt a).pos < (z.pt b).pos := by rw [z.pos,z.pos]; exact hab
      have hp := z.pays hab.le (hb.trans hj)
      by_cases hadj : b = a+1
      · subst b
        let e := g.arc u h hva hvb ho hp false (by simp)
        refine ⟨e,rfl,rfl,?_⟩
        rw [slice_single]
        change (ordinary child (s-h) (z.gap hab (hb.trans hj))).family.can (T a)
        by_cases hn : (T a).Nonempty
        · obtain ⟨h₀,h₁,h₂,_,hc⟩ := hr a ha hb hn
          have hi : (z.gap hab (hb.trans hj)).inner := by
            simp only [Gap.inner,gap,z.pos]
            exact ⟨h₀,h₁,trivial⟩
          rw [ordinary,ite_eq_left hi]
          exact hc _ (by omega)
        · rw [not_nonempty_iff_eq_empty.mp hn]; exact Problem.empty _
      · have hgap : a+1 < b := by omega
        let e := g.arc u h hva hvb ho hp true (fun _ => ⟨by rw [z.pos,z.pos]; exact hgap,
          z.hidden_refine hide hgap (hb.trans hj)⟩)
        refine ⟨e,rfl,rfl,?_⟩
        change (stage u child (s-h) (2*h) (by omega) (z.gap hab (hb.trans hj))).family.can
          (slice T a b)
        apply ih (s-h) (by have := C.P.hp; omega)
        intro l hl hl' hn
        obtain ⟨h₀,h₁,_,h₃,hc⟩ := hr l (ha.trans hl) (hl'.trans_le hb) hn
        have ht := z.hidden_pair hide hgap hl hl'
        exact ⟨h₀,h₁,by omega,by omega,fun t ht' => hc t (by omega)⟩
    · rename_i hs
      have he : slice T i j = ∅ := by
        apply slice_empty
        intro l hl hl' hn
        obtain ⟨_,_,h₂,h₃,_⟩ := hr l hl hl' hn
        omega
      rw [he]
      exact Problem.empty _

theorem start_stage (s : ℕ)
    (hr : ∀ l, l < C.P.q+2 → (T l).Nonempty →
      1 ≤ l ∧ ∃ hl : l ≤ C.P.q, 4*z.pair l ≤ s ∧
        ∀ t, s ≤ t+4*z.pair l → (child t (z.step l hl)).family.can (T l)) :
    (stage u child s C.P.p le_rfl (z.gap (by omega : 0 < C.P.q+2) le_rfl)).family.can
      (slice T 0 (C.P.q+2)) := by
  apply z.threshold T child
  intro l _ hl hn
  obtain ⟨h₀,h₁,h₂,hc⟩ := hr l hl hn
  have hp : C.P.p ≤ z.pair l := (X.lower_bits C d _).trans (le_max_left ..)
  exact ⟨h₀,h₁,by omega,by omega,fun t ht => hc t (by omega)⟩

end GroupSteiner.Tour.Chart
