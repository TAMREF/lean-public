import GroupSteiner.CompressedTour.Packing
import GroupSteiner.CompressedTour.GapSize

/-! A subgap keeps the original center and the original counters.
Subtracting the left counter gives exactly the local allocation. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

structure Point (V : Type) where
  pos : ℕ
  label : V
  spent : ℕ

variable {V : Type} {X : Space V} {C : Layout} {d : ℕ}

def Pays (X : Space V) (C : Layout) (d : ℕ) (a b : Point V) :=
  X.dist a.label b.label + a.spent * C.unit d ≤ b.spent * C.unit d

theorem Pays.mono {a b : Point V} (h : Pays X C d a b) : a.spent ≤ b.spent := by
  have hm : (a.spent:ℝ) * C.unit d ≤ b.spent * C.unit d :=
    (le_add_of_nonneg_left (X.nonneg _ _)).trans h
  exact_mod_cast le_of_mul_le_mul_right hm (C.unit_pos d)

theorem Pays.trans {a b c : Point V} (h : Pays X C d a b) (k : Pays X C d b c) :
    Pays X C d a c := by
  unfold Pays at *
  linarith only [h,k,X.tri a.label b.label c.label]

theorem Pays.link {a b : Point V} (h : Pays X C d a b) :
    X.dist a.label b.label ≤ (↑(b.spent - a.spent):ℝ) * C.unit d := by
  rw [Nat.cast_sub h.mono,sub_mul,le_sub_iff_add_le]
  exact h

structure Gap (X : Space V) (C : Layout) (d : ℕ) where
  left : Point V
  right : Point V
  ordered : left.pos < right.pos
  last : right.pos ≤ C.P.q+2
  cap : right.spent ≤ C.limit
  pays : Pays X C d left right

namespace Gap
variable [Fintype V] (g : Gap X C d) (u : V) (h : ℕ)

def interior (p : Point V) :=
  g.left.pos < p.pos ∧ p.pos < g.right.pos ∧ p.label ∈ X.shortLabels C d u h ∧
    g.left.spent ≤ p.spent ∧ p.spent ≤ g.right.spent

def pool :=
  (range (C.P.q+3) ×ˢ
    (insert g.left.label (insert g.right.label (X.shortLabels C d u h)) ×ˢ
    range (C.limit+1))).image (fun a => Point.mk a.1 a.2.1 a.2.2)

def vertices := (g.pool u h).filter (fun p => p = g.left ∨ p = g.right ∨ g.interior u h p)

theorem mem_pool (p : Point V) (hp : p.pos ≤ C.P.q+2)
    (hl : p.label ∈ insert g.left.label (insert g.right.label (X.shortLabels C d u h)))
    (hc : p.spent ≤ C.limit) : p ∈ g.pool u h :=
  mem_image.mpr ⟨(p.pos,p.label,p.spent),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp),
    mem_product.mpr ⟨hl,mem_range.mpr (Nat.lt_succ_of_le hc)⟩⟩,rfl⟩

theorem left_mem : g.left ∈ g.vertices u h :=
  mem_filter.mpr ⟨g.mem_pool u h _ (g.ordered.le.trans g.last) (mem_insert_self _ _)
    (g.pays.mono.trans g.cap),Or.inl rfl⟩

theorem right_mem : g.right ∈ g.vertices u h :=
  mem_filter.mpr ⟨g.mem_pool u h _ g.last (mem_insert_of_mem (mem_insert_self _ _))
    g.cap,Or.inr (Or.inl rfl)⟩

theorem inside_mem {p : Point V} (hp : g.interior u h p) : p ∈ g.vertices u h :=
  mem_filter.mpr ⟨g.mem_pool u h _ (hp.2.1.le.trans g.last)
    (mem_insert_of_mem (mem_insert_of_mem hp.2.2.1)) (hp.2.2.2.2.trans g.cap),Or.inr (Or.inr hp)⟩

theorem bounds {p : Point V} (hp : p ∈ g.vertices u h) :
    g.left.pos ≤ p.pos ∧ p.pos ≤ g.right.pos ∧
    g.left.spent ≤ p.spent ∧ p.spent ≤ g.right.spent := by
  rcases (mem_filter.mp hp).2 with rfl|rfl|hp
  · exact ⟨le_rfl,g.ordered.le,le_rfl,g.pays.mono⟩
  · exact ⟨g.ordered.le,le_rfl,g.pays.mono,le_rfl⟩
  · exact ⟨hp.1.le,hp.2.1.le,hp.2.2.2⟩

theorem vertex_count (hh : C.P.p ≤ h) : (g.vertices u h).card ≤ 2^(7*h+8) := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_product,card_product,card_range,card_range,← mul_assoc]
  apply le_trans _ (C.key_size hh)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply (card_insert_le _ _).trans
  have hl := (card_insert_le g.right.label _).trans
    (Nat.add_le_add_right (X.short_card C d u h) 1)
  omega

end Gap
end GroupSteiner.Tour
