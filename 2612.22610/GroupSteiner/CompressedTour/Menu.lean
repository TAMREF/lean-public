import GroupSteiner.CompressedTour.Threshold

/-! Converting a feasible allocation into a gap chart. The entire surplus
goes on the first outside link, leaving every child budget unchanged. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} [Fintype V] {X : Space V} {C : Layout} {d : ℕ}
    {b : Block X C (d+1)}

omit [Fintype V] in
theorem Block.ext {a b : Block X C d} (hs : a.start = b.start)
    (ht : a.stop = b.stop) (hc : a.budget = b.budget) : a = b := by
  cases a; cases b; congr

omit [Fintype V] in
theorem Gap.ext {a b : Gap X C d} (hs : a.left = b.left) (ht : a.right = b.right) :
    a = b := by cases a; cases b; congr

structure Menu (b : Block X C (d+1)) where
  z : ℕ → V
  alloc : ℕ → ℕ
  first : ℕ
  last : ℕ
  inside : ∀ i, i ≤ C.P.q → z i ∈ X.admissible C d b.start
  paid : ∀ i, i < C.P.q → X.dist (z i) (z (i+1)) ≤ alloc i * C.unit d
  lhs : X.dist b.start (z 0) ≤ first * C.unit d
  rhs : X.dist (z C.P.q) b.stop ≤ last * C.unit d
  total : first + (∑ i ∈ range C.P.q, alloc i) + last ≤ C.P.q * b.budget

namespace Menu
variable (m : Menu b) {i : ℕ}

def offset := C.P.q*b.budget - ((∑ i ∈ range C.P.q, m.alloc i)+m.last)

def pt : ℕ → Point V
  | 0 => ⟨0,b.start,0⟩
  | i+1 =>
    if i ≤ C.P.q then ⟨i+1,m.z i,m.offset + ∑ l ∈ range i, m.alloc l⟩
    else ⟨i+1,b.stop,C.P.q*b.budget⟩

theorem pt_eq (hi : i ≤ C.P.q) :
    m.pt (i+1) = ⟨i+1,m.z i,m.offset + ∑ l ∈ range i, m.alloc l⟩ := by
  rw [pt,ite_eq_left hi]

theorem end_eq : m.pt (C.P.q+2) = ⟨C.P.q+2,b.stop,C.P.q*b.budget⟩ := by
  rw [pt,ite_eq_right (by omega)]

theorem step_paid (i : ℕ) (hi : i < C.P.q+2) : Pays X C d (m.pt i) (m.pt (i+1)) := by
  have ht := m.total
  cases i with
  | zero =>
    rw [m.pt_eq (Nat.zero_le C.P.q)]
    simp only [Pays,pt,range_zero,sum_empty,add_zero,Nat.cast_zero,zero_mul]
    have he : m.first ≤ m.offset := by unfold offset; omega
    exact m.lhs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (C.unit_pos d).le)
  | succ i =>
    have he : i ≤ C.P.q := by omega
    rw [m.pt_eq he]
    rcases eq_or_lt_of_le he with rfl|he
    · rw [m.end_eq]
      have ht' : m.offset + (∑ l ∈ range C.P.q, m.alloc l) + m.last = C.P.q*b.budget := by
        unfold offset; omega
      simp only [Pays]
      rw [← ht',Nat.cast_add _ m.last,add_mul,add_comm]
      exact add_le_add le_rfl m.rhs
    · rw [m.pt_eq he,sum_range_succ,← add_assoc]
      simp only [Pays]
      rw [Nat.cast_add _ (m.alloc i),add_mul,add_comm]
      exact add_le_add le_rfl (m.paid i he)

def chart (hc : b.budget ≤ C.cap) : Chart X C d b.start where
  pt := m.pt
  pos := by
    intro i
    cases i with
    | zero => rfl
    | succ i => rw [pt]; split <;> rfl
  paid := m.step_paid
  cap := by rw [m.end_eq]; exact Nat.mul_le_mul_left _ hc
  ok := by
    rintro (_|i) hi hj
    · omega
    · rw [m.pt_eq (by omega)]
      exact m.inside i (by omega)

def piece (i : ℕ) (hi : i < C.P.q) : Block X C d :=
  ⟨m.z i,m.z (i+1),m.alloc i,m.paid i hi⟩

def charge (i : ℕ) := 4 * max (X.bits C d (m.z i)) (X.bits C d (m.z (i+1)))

theorem pair_eq (hc : b.budget ≤ C.cap) (hi : i < C.P.q) :
    4*(m.chart hc).pair (i+1) = m.charge i := by
  change 4*max (X.bits C d (m.pt (i+1)).label) (X.bits C d (m.pt (i+1+1)).label) = _
  rw [m.pt_eq hi.le,m.pt_eq hi]; rfl

theorem piece_eq (hc : b.budget ≤ C.cap) (hi : i < C.P.q) :
    (m.chart hc).step (i+1) hi = m.piece i hi := by
  apply Block.ext
  · change (m.pt (i+1)).label = _
    rw [m.pt_eq hi.le]; rfl
  · change (m.pt (i+1+1)).label = _
    rw [m.pt_eq hi]; rfl
  · change (m.pt (i+1+1)).spent - (m.pt (i+1)).spent = m.alloc i
    rw [m.pt_eq hi.le,m.pt_eq hi,sum_range_succ]
    dsimp only
    omega

theorem full_eq (hc : b.budget ≤ C.cap) :
    b.full hc = (m.chart hc).gap (by omega : 0 < C.P.q+2) le_rfl :=
  Gap.ext rfl m.end_eq.symm

end Menu
end GroupSteiner.Tour
