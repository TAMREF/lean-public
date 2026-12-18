import DirectedSteiner.Rounding.Compression

/-! The range below an entering path is a half-open interval in the
depth-first leaf order. A block outside the range retains the old root. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


structure Interval where
  a : ℕ
  b : ℕ

namespace Interval

def Inside (i j : Interval) := j.a ≤ i.a ∧ i.b ≤ j.b
def Cuts (i j W : Interval) := i.Inside W ∧ ¬j.Inside W

def single (n : ℕ) : Interval := ⟨n,n+1⟩

theorem Inside.trans {i j k : Interval} (hi : i.Inside j) (hj : j.Inside k) : i.Inside k :=
  ⟨hj.1.trans hi.1,hi.2.trans hj.2⟩

end Interval
namespace Canopy
variable {V : Type}

def span (t : Canopy V) (k : ℕ) : Interval := ⟨k,k+t.size⟩

def name : Canopy V → ℕ → Interval → V
  | leaf e, k, I => if I.Inside ((leaf e).span k) then e.dst else e.src
  | fork e a b, k, I =>
    if I.Inside ((fork e a b).span k) then
      if I.Inside (a.span k) then a.name k I
      else if I.Inside (b.span (k+a.size)) then b.name (k+a.size) I else e.dst
    else e.src

def cut (e : Leg V) (W I J : Interval) : Arcs V :=
  if I.Cuts J W then e.path else ∅

def steps : Canopy V → ℕ → Interval → Interval → Arcs V
  | leaf e, k, I, J => cut e ((leaf e).span k) I J
  | fork e a b, k, I, J => cut e ((fork e a b).span k) I J ∪
      (a.steps k I J ∪ b.steps (k+a.size) I J)

theorem outside {I : Interval} {k : ℕ} {t : Canopy V} (h : ¬I.Inside (t.span k)) :
    t.name k I = t.root := by
  cases t <;> rw [name,ite_eq_right h] <;> rfl

theorem left (e : Leg V) (a b : Canopy V) (k : ℕ) :
    (a.span k).Inside ((fork e a b).span k) := by
  simp [Interval.Inside,span,size]

theorem right (e : Leg V) (a b : Canopy V) (k : ℕ) :
    (b.span (k+a.size)).Inside ((fork e a b).span k) := by
  simp [Interval.Inside,span,size,add_assoc]

theorem separate {I : Interval} {k : ℕ} {a b : Canopy V} (hi : I.a < I.b)
    (ha : I.Inside (a.span k)) (hb : I.Inside (b.span (k+a.size))) : False := by
  exact hi.not_ge (ha.2.trans hb.1)

theorem at_site {t : Canopy V} (ht : t.proper) (k : ℕ) (v : V) (hv : v ∈ t.sites) :
    ∃ i : ℕ, k ≤ i ∧ i < k+t.size ∧ t.name k (Interval.single i) = v := by
  induction t generalizing k with
  | leaf e =>
    have he := mem_singleton.mp hv
    exact ⟨k,le_rfl,by rw [size]; omega,by rw [name,ite_eq_left ⟨le_rfl,le_rfl⟩]; exact he.symm⟩
  | fork e a b ih jh =>
    obtain ⟨ha,hb,_⟩ := ht
    rcases mem_union.mp hv with h|h
    · obtain ⟨i,hi,hj,he⟩ := ih ha k h
      have hx : (Interval.single i).Inside (a.span k) := ⟨hi,hj⟩
      refine ⟨i,hi,by rw [size]; omega,?_⟩
      rw [name,ite_eq_left (hx.trans (left e a b k)),ite_eq_left hx,he]
    · obtain ⟨i,hi,hj,he⟩ := jh hb (k+a.size) h
      have hx : (Interval.single i).Inside (b.span (k+a.size)) := ⟨hi,hj⟩
      have hn : ¬(Interval.single i).Inside (a.span k) :=
        fun hz => separate (show i < i+1 by omega) hz hx
      refine ⟨i,by omega,by rw [size]; omega,?_⟩
      rw [name,ite_eq_left (hx.trans (right e a b k)),ite_eq_right hn,ite_eq_left hx,he]

end Canopy
end DirectedSteiner.Rounding
