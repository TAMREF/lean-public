import GroupSteiner.CompressedTour.Menu

/-! An interval can realize the union of the requested child reports.
Only children with a nonempty request need any remaining allowance. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour.Menu
open Search

variable {V G : Type} [Fintype V] [DecidableEq G] {X : Space V} {C : Layout}
    {s d : ℕ} {b : Block X C (d+1)} {f : V → Finset G} (m : Menu b)

def targets (q : ℕ) (T : ℕ → Finset G) : ℕ → Finset G
  | 0 => ∅
  | i+1 => if i < q then T i else ∅

theorem expand (hc : b.budget ≤ C.cap) (T : ℕ → Finset G)
    (req : ∀ i (hi : i < C.P.q), (T i).Nonempty → m.charge i ≤ s ∧
      ∀ t, s ≤ t + m.charge i → (interval f d t (m.piece i hi)).family.can (T i)) :
    (interval f (d+1) s b).family.can ((range C.P.q).biUnion T) := by
  rw [interval,dite_eq_left hc,m.full_eq hc]
  apply Family.down _ ((m.chart hc).start_stage (targets C.P.q T) (interval f d) s ?_)
  · intro a ha
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ha
    have hq := mem_range.mp hi
    exact mem_biUnion.mpr ⟨i+1,mem_Ico.mpr ⟨by omega,by omega⟩,by
      rw [targets,ite_eq_left hq]; exact ht⟩
  · intro l hl hn
    cases l with
    | zero => simp [targets] at hn
    | succ i =>
      rw [targets] at hn
      split at hn
      · rename_i hi
        refine ⟨by omega,hi,?_⟩
        rw [m.pair_eq hc hi,m.piece_eq hc hi,targets,ite_eq_left hi]
        exact req i hi hn
      · simp at hn

end GroupSteiner.Tour.Menu
