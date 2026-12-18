import GroupSteiner.CompressedTour.Gap

/-! The gap graph is an explicit finite multigraph. False denotes the
ordinary arc, true a second arc for refinement. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V : Type} [Fintype V] {X : Space V} {C : Layout} {d : ℕ}

def MayRefine (X : Space V) (C : Layout) (d : ℕ) (u : V) (h : ℕ) :=
  ∃ z ∈ X.admissible C d u, h < X.bits C d z

namespace Gap
variable (g : Gap X C d) (u : V) (h : ℕ)

def arcs := ((g.vertices u h ×ˢ g.vertices u h) ×ˢ (univ : Finset Bool)).filter (fun a =>
  a.1.1.pos < a.1.2.pos ∧ Pays X C d a.1.1 a.1.2 ∧
    (a.2 = true → a.1.1.pos+1 < a.1.2.pos ∧ MayRefine X C d u h))

abbrev Arc := ↥(g.arcs u h)

theorem arc_data (e : g.Arc u h) :
    e.val.1.1 ∈ g.vertices u h ∧ e.val.1.2 ∈ g.vertices u h ∧
      e.val.1.1.pos < e.val.1.2.pos ∧ Pays X C d e.val.1.1 e.val.1.2 ∧
      (e.val.2 = true → e.val.1.1.pos+1 < e.val.1.2.pos ∧ MayRefine X C d u h) := by
  obtain ⟨hp,ha⟩ := mem_filter.mp e.property
  exact ⟨(mem_product.mp (mem_product.mp hp).1).1,(mem_product.mp (mem_product.mp hp).1).2,ha⟩

def arc {a b : Point V} (ha : a ∈ g.vertices u h) (hb : b ∈ g.vertices u h)
    (ho : a.pos < b.pos) (hp : Pays X C d a b)
    (r : Bool) (hr : r = true → a.pos+1 < b.pos ∧ MayRefine X C d u h) :
    g.Arc u h :=
  ⟨((a,b),r),mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,mem_univ _⟩,ho,hp,hr⟩⟩

def piece (e : g.Arc u h) : Gap X C d where
  left := e.val.1.1
  right := e.val.1.2
  ordered := (g.arc_data u h e).2.2.1
  last := ((g.bounds u h (g.arc_data u h e).2.1).2.1).trans g.last
  cap := ((g.bounds u h (g.arc_data u h e).2.1).2.2.2).trans g.cap
  pays := (g.arc_data u h e).2.2.2.1

def graph : DAG (Point V) (g.Arc u h) where
  source := g.left
  sink := g.right
  distinct := fun he => g.ordered.ne (congrArg Point.pos he)
  tail e := e.val.1.1
  head e := e.val.1.2
  rank := Point.pos
  up e := (g.arc_data u h e).2.2.1

theorem arc_count : Fintype.card (g.Arc u h) ≤ 2 * (g.vertices u h).card^2 := by
  unfold Arc
  rw [Fintype.card_coe]
  apply (card_filter_le _ _).trans
  rw [card_product,card_product,card_univ,Fintype.card_bool,sq,mul_comm _ 2]

theorem graph_bounds (hh : C.P.p ≤ h) : (g.graph u h).Bounds C.P h where
  lower := hh
  arcs := (g.arc_count u h).trans (C.double_square hh (g.vertex_count u h hh))
  path := by
    let e := g.arc u h (g.left_mem u h) (g.right_mem u h) g.ordered g.pays false (by simp)
    exact ⟨[e],.cons e (.nil _)⟩
  short := by
    intro l hp
    have hl : g.left.pos + l.length ≤ g.right.pos := hp.length_rank
    exact (Nat.le_add_left _ _).trans (hl.trans g.last)

end Gap
end GroupSteiner.Tour
