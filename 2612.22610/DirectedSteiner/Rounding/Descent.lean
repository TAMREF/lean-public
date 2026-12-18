import DirectedSteiner.Rounding.Interval

/-! A downward step crosses exactly the compressed path intervals entered by the child block. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Canopy
variable {V : Type} {I J W : Interval} {k : ℕ} {t : Canopy V}

theorem descends (ht : t.proper) (hi : I.a < I.b) (h : I.Inside J) :
    Reach (t.name k J) (t.steps k I J) (t.name k I) := by
  induction t generalizing k with
  | leaf e =>
    rw [name,name,steps]
    by_cases hs : I.Inside ((leaf e).span k)
    · rw [ite_eq_left hs]
      split
      · exact .root
      · rename_i hn; rw [cut,ite_eq_left (show I.Cuts J _ from ⟨hs,hn⟩)]; exact e.connects
    · rw [ite_eq_right hs,ite_eq_right (fun hh => hs (h.trans hh))]
      exact .root
  | fork e a b ih jh =>
    by_cases hs : I.Inside ((fork e a b).span k)
    swap
    · rw [outside hs,outside (fun hh => hs (h.trans hh))]
      exact .root
    obtain ⟨ha,hb,hra,hrb,_⟩ := ht
    rw [steps,name,name,ite_eq_left hs]
    by_cases hl : J.Inside (a.span k)
    · rw [ite_eq_left (hl.trans (left e a b k)),ite_eq_left hl,ite_eq_left (h.trans hl)]
      exact (ih ha).mono ((subset_union_left (s₂:=b.steps (k+a.size) I J)).trans
        subset_union_right)
    rw [ite_eq_right hl]
    by_cases hr : J.Inside (b.span (k+a.size))
    · rw [ite_eq_left (hr.trans (right e a b k)),ite_eq_left hr,
        ite_eq_right (fun hh => separate hi hh (h.trans hr)),ite_eq_left (h.trans hr)]
      exact (jh hb).mono (subset_union_right.trans subset_union_right)
    rw [ite_eq_right hr]
    have base : Reach (if J.Inside ((fork e a b).span k) then e.dst else e.src)
        (cut e ((fork e a b).span k) I J) e.dst := by
      split
      · exact .root
      · rename_i hn; rw [cut,ite_eq_left (show I.Cuts J _ from ⟨hs,hn⟩)]; exact e.connects
    by_cases hil : I.Inside (a.span k)
    · rw [ite_eq_left hil]
      have he := ih ha (k:=k)
      rw [outside hl,hra] at he
      exact concatenate base he subset_union_left (subset_union_left.trans subset_union_right)
    rw [ite_eq_right hil]
    by_cases hir : I.Inside (b.span (k+a.size))
    · rw [ite_eq_left hir]
      have he := jh hb (k:=k+a.size)
      rw [outside hr,hrb] at he
      exact concatenate base he subset_union_left (subset_union_right.trans subset_union_right)
    · rw [ite_eq_right hir]
      exact base.mono subset_union_left

theorem in_cut {x : V × V} {e : Leg V} (hx : x ∈ cut e W I J) :
    x ∈ e.path ∧ I.Cuts J W := by
  unfold cut at hx
  split at hx
  · exact ⟨hx,by assumption⟩
  · simp at hx

theorem loaded {x : V × V} (hx : x ∈ t.steps k I J) : 0 < t.load x := by
  induction t generalizing k with
  | leaf e =>
    rw [steps] at hx
    rw [load_leaf,ite_eq_left (in_cut hx).1]
    exact Nat.one_pos
  | fork e a b ih jh =>
    rw [load_fork]
    rw [steps] at hx
    rcases mem_union.mp hx with he|he
    · rw [ite_eq_left (in_cut he).1]; omega
    · rcases mem_union.mp he with he|he
      · have := ih he; omega
      · have := jh he; omega

theorem single_span {x : V × V} (hl : t.load x ≤ 1) (k : ℕ) :
    ∃ W, ∀ I J, x ∈ t.steps k I J → I.Cuts J W := by
  induction t generalizing k with
  | leaf e =>
    exact ⟨(leaf e).span k,fun _ _ hx => (in_cut (by rw [steps] at hx; exact hx)).2⟩
  | fork e a b ih jh =>
    rw [load_fork] at hl
    by_cases he : x ∈ e.path
    · rw [ite_eq_left he] at hl
      refine ⟨(fork e a b).span k,fun I J hx => ?_⟩
      rw [steps] at hx
      rcases mem_union.mp hx with hx|hx
      · exact (in_cut hx).2
      · rcases mem_union.mp hx with hx|hx <;> have := loaded hx <;> omega
    rw [ite_eq_right he] at hl
    by_cases ha : a.load x = 0
    · obtain ⟨W,hw⟩ := jh (by omega) (k+a.size)
      refine ⟨W,fun I J hx => ?_⟩
      rw [steps] at hx
      rcases mem_union.mp hx with hx|hx
      · exact (he (in_cut hx).1).elim
      · rcases mem_union.mp hx with hx|hx
        · have := loaded hx; omega
        · exact hw I J hx
    · obtain ⟨W,hw⟩ := ih (by omega) k
      refine ⟨W,fun I J hx => ?_⟩
      rw [steps] at hx
      rcases mem_union.mp hx with hx|hx
      · exact (he (in_cut hx).1).elim
      · rcases mem_union.mp hx with hx|hx
        · exact hw I J hx
        · have := loaded hx; omega

end Canopy
end DirectedSteiner.Rounding
