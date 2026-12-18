import GroupSteiner.CompressedTour.Builder

/-! A prescribed list of boundaries with cumulative counters, used only for
completeness. Each increase already pays for the adjacent link. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} {X : Space V} {C : Layout} {d : ℕ} {u : V} {i j k h : ℕ}

def slice [DecidableEq G] (T : ℕ → Finset G) (i j : ℕ) := (Ico i j).biUnion T

theorem slice_join [DecidableEq G] (T : ℕ → Finset G) (hi : i ≤ j) (hj : j ≤ k) :
    slice T i k = slice T i j ∪ slice T j k := by
  unfold slice
  rw [← union_biUnion,Ico_union_Ico_eq_Ico hi hj]

@[simp] theorem slice_single [DecidableEq G] (T : ℕ → Finset G) (i : ℕ) :
    slice T i (i+1) = T i := by simp [slice]

theorem slice_empty [DecidableEq G] {T : ℕ → Finset G}
    (ht : ∀ t, i ≤ t → t < j → (T t).Nonempty → False) : slice T i j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨t,ht',hh⟩ := mem_biUnion.mp ha
  exact ht t (mem_Ico.mp ht').1 (mem_Ico.mp ht').2 ⟨a,hh⟩

variable [Fintype V]
structure Chart (X : Space V) (C : Layout) (d : ℕ) (u : V) where
  pt : ℕ → Point V
  pos : ∀ i, (pt i).pos = i
  paid : ∀ i, i < C.P.q+2 → Pays X C d (pt i) (pt (i+1))
  cap : (pt (C.P.q+2)).spent ≤ C.limit
  ok : ∀ i, 0 < i → i < C.P.q+2 → (pt i).label ∈ X.admissible C d u

namespace Chart
variable (z : Chart X C d u)

theorem pays (h : i ≤ j) (hj : j ≤ C.P.q+2) : Pays X C d (z.pt i) (z.pt j) := by
  induction h with
  | refl => simp [Pays,X.self]
  | @step n h ih => exact (ih (by omega)).trans (z.paid n hj)

def gap (h : i < j) (hj : j ≤ C.P.q+2) : Gap X C d where
  left := z.pt i
  right := z.pt j
  ordered := by rw [z.pos,z.pos]; exact h
  last := by rw [z.pos]; exact hj
  cap := (z.pays hj le_rfl).mono.trans z.cap
  pays := z.pays h.le hj

def bit (i : ℕ) := X.bits C d (z.pt i).label
def pair (i : ℕ) := max (z.bit i) (z.bit (i+1))

theorem vertex (hij : i < j) (hj : j ≤ C.P.q+2)
    (hi : i < k) (hk : k < j) (hb : z.bit k ≤ h) :
    z.pt k ∈ (z.gap hij hj).vertices u h := by
  apply Gap.inside_mem
  unfold Gap.interior
  simp only [gap,z.pos]
  exact ⟨hi,hk,mem_filter.mpr ⟨z.ok k (by omega) (by omega),hb⟩,
    (z.pays hi.le (by omega)).mono,(z.pays hk.le hj).mono⟩

def Hidden (h i j : ℕ) := ∀ t, i < t → t < j → h < z.bit t

theorem hidden_pair {l : ℕ} (hz : z.Hidden h i j) (hij : i+1 < j)
    (hl : i ≤ l) (hr : l < j) : h < z.pair l := by
  rcases eq_or_lt_of_le hl with he|he
  · subst l
    exact (hz (i+1) (by omega) hij).trans_le (le_max_right ..)
  · exact (hz l he hr).trans_le (le_max_left ..)

theorem hidden_refine (hz : z.Hidden h i j) (hij : i+1 < j) (hj : j ≤ C.P.q+2) :
    MayRefine X C d u h :=
  ⟨_,z.ok (i+1) (by omega) (by omega),hz _ (by omega) hij⟩

end Chart
end GroupSteiner.Tour
