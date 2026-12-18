import GroupSteiner.CompressedTour.Sound
import GroupSteiner.RecursiveSearch.Printer

/-! Link lists carried by the retained query references. They concatenate
without copying the reports or searching over possible realizations. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} {X : Space V} {C : Layout} {d : ℕ}

def Route.links : {u v : V} → Route V u v → List (V × V)
  | _, _, .link u v => [(u,v)]
  | _, _, .join a b => a.links ++ b.links

theorem Route.links_length {u v : V} (z : Route V u v) : z.links.length = z.count := by
  induction z with
  | link => rfl
  | join _ _ ih ik => rw [links,List.length_append,ih,ik,count]

variable [DecidableEq G] {f : V → Finset G} {a b : Finset G}
    {i j k : Point V} {l q : List (V × V)}

def PrintCross (X : Space V) (C : Layout) (d : ℕ) (f : V → Finset G)
    (i j : Point V) : Meaning G (V × V) := fun a l =>
  ∃ z : Route V i.label j.label, z.links = l ∧
    z.cost X + i.spent*C.unit d ≤ j.spent*C.unit d ∧
    C.price d i.pos + z.count ≤ C.price d j.pos ∧ a ⊆ z.report f

def Block.prints (b : Block X C d) (f : V → Finset G) : Meaning G (V × V) := fun a l =>
  ∃ z : Route V b.start b.stop, z.links = l ∧ z.cost X ≤ b.budget*C.unit d ∧
    z.count ≤ C.links d ∧ a ⊆ z.report f

theorem PrintCross.join (p : PrintCross X C d f i j a l) (r : PrintCross X C d f j k b q) :
    PrintCross X C d f i k (a ∪ b) (l ++ q) := by
  obtain ⟨z,rfl,hz,hm,ha⟩ := p
  obtain ⟨w,rfl,hw,hn,hb⟩ := r
  refine ⟨.join z w,rfl,?_,?_,union_subset_union ha hb⟩
  · rw [Route.cost]; linarith only [hz,hw]
  · rw [Route.count]; omega

def Gap.data (g : Gap X C d) (f : V → Finset G) := PrintCross X C d f g.left g.right

theorem Gap.direct (g : Gap X C d) :
    g.data f ∅ [(g.left.label,g.right.label)] :=
  ⟨.link _ _,rfl,g.pays,C.price_lt d g.ordered,empty_subset _⟩

theorem Gap.from_child (g : Gap X C d) (hi : g.inner) (h : g.block.prints f a l) :
    g.data f a l := by
  obtain ⟨z,hz,hc,hm,ha⟩ := h
  refine ⟨z,hz,?_,?_,ha⟩
  · change z.cost X ≤ ((g.right.spent-g.left.spent:ℕ):ℝ)*C.unit d at hc
    rw [Nat.cast_sub g.pays.mono,sub_mul,le_sub_iff_add_le] at hc
    exact hc
  · exact (Nat.add_le_add_left hm _).trans_eq (C.price_step d hi.1 hi.2.1 hi.2.2)

theorem Block.from_full {b : Block X C (d+1)} {hc : b.budget ≤ C.cap}
    (h : (b.full hc).data f a l) : b.prints f a l := by
  obtain ⟨z,hz,ht,hm,ha⟩ := h
  refine ⟨z,hz,?_,?_,ha⟩
  · simp only [Block.full,Nat.cast_zero,zero_mul,add_zero,Nat.cast_mul] at ht
    rw [C.unit_succ]
    exact ht.trans_eq (by ring)
  · exact (Nat.le_add_left _ _).trans (hm.trans (C.price_end d))

variable [Fintype V]

theorem printed_path (g : Gap X C d) (u : V) (h : ℕ) (f : V → Finset G)
    {e : List (g.Arc u h)} (hp : (g.graph u h).Path i e j)
    (hc : Pieces (fun p => (g.piece u h p).data f) e a l) :
    (i = j ∧ a = ∅ ∧ l = []) ∨ PrintCross X C d f i j a l := by
  induction hp generalizing a l with
  | nil => cases hc; exact Or.inl ⟨rfl,rfl,rfl⟩
  | @cons e t v hp ih =>
    cases hc with
    | @cons _ _ s a l q he ht =>
      right
      rcases ih ht with ⟨rfl,rfl,rfl⟩|hr
      · rw [union_empty,List.append_nil]; exact he
      · exact PrintCross.join he hr

end GroupSteiner.Tour
