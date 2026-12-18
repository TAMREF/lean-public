import GroupSteiner.CompressedTour.Route
import GroupSteiner.CompressedTour.Builder

/-! Soundness for every path, without any hypothesis on a comparison tour. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} [DecidableEq G] {X : Space V} {C : Layout} {d h s : ℕ}
  {f : V → Finset G} {a b : Finset G} {i j k : Point V}

def Cross (X : Space V) (C : Layout) (d : ℕ) (f : V → Finset G)
    (i j : Point V) (a : Finset G) :=
  ∃ z : Route V i.label j.label,
    z.cost X + i.spent*C.unit d ≤ j.spent*C.unit d ∧
    C.price d i.pos + z.count ≤ C.price d j.pos ∧ a ⊆ z.report f

theorem Cross.direct (g : Gap X C d) :
    Cross X C d f g.left g.right ∅ :=
  ⟨.link _ _,g.pays,C.price_lt d g.ordered,empty_subset _⟩

theorem Cross.join (p : Cross X C d f i j a) (q : Cross X C d f j k b) :
    Cross X C d f i k (a ∪ b) := by
  obtain ⟨z,hz,hm,ha⟩ := p
  obtain ⟨w,hw,hn,hb⟩ := q
  refine ⟨.join z w,?_,?_,union_subset_union ha hb⟩
  · rw [Route.cost]; linarith only [hz,hw]
  · rw [Route.count]; omega

def Block.Sound (b : Block X C d) (f : V → Finset G) (p : Problem C.P G s) :=
  ∀ a, p.family.can a →
    Realizes X f b.start b.stop (b.budget*C.unit d) (C.links d) a

theorem ordinary_sound {child : Next X C d G}
    (hc : ∀ t (b : Block X C d), b.Sound f (child t b)) (g : Gap X C d)
    (ha : (ordinary child s g).family.can a) : Cross X C d f g.left g.right a := by
  unfold ordinary at ha
  split at ha
  · rename_i hi
    obtain ⟨z,hz,hm,hsub⟩ := hc s g.block a ha
    refine ⟨z,?_,?_,hsub⟩
    · change z.cost X ≤ ((g.right.spent-g.left.spent:ℕ):ℝ)*C.unit d at hz
      rw [Nat.cast_sub g.pays.mono,sub_mul,le_sub_iff_add_le] at hz
      exact hz
    · exact (Nat.add_le_add_left hm _).trans_eq (C.price_step d hi.1 hi.2.1 hi.2.2)
  · rw [subset_empty.mp (Problem.leaf_iff.mp ha)]
    exact Cross.direct g

variable [Fintype V]

theorem along (g : Gap X C d) (u : V) (h : ℕ)
    {F : g.Arc u h → Family G}
    (sound : ∀ e a, (F e).can a →
      Cross X C d f ((g.graph u h).tail e) ((g.graph u h).head e) a)
    {l : List (g.Arc u h)} (hp : (g.graph u h).Path i l j) (hc : Covers F l a) :
    (i = j ∧ a = ∅) ∨ Cross X C d f i j a := by
  induction hp generalizing a with
  | nil => cases hc; exact Or.inl ⟨rfl,rfl⟩
  | @cons e l v hp ih =>
    cases hc with
    | @cons _ _ s t hs ht =>
      have H := sound e s hs
      right
      rcases ih ht with ⟨rfl,rfl⟩|q
      · rw [union_empty]; exact H
      · exact H.join q

theorem stage_sound {child : Next X C d G} (hc : ∀ t (b : Block X C d), b.Sound f (child t b)) (u : V)
    (hh : C.P.p ≤ h) (g : Gap X C d)
    (ha : (stage u child s h hh g).family.can a) : Cross X C d f g.left g.right a := by
  induction s using Nat.strong_induction_on generalizing h g a with
  | ind s ih =>
    rw [stage] at ha
    split at ha
    · rename_i hs
      obtain ⟨l,hp,ht⟩ := Problem.node_iff.mp ha
      have hall := along (f:=f) g u h (F:=_) (fun e b hb => by
        dsimp only at hb
        split at hb
        · exact ih (s-h) (by have := C.P.hp; omega) (by omega : C.P.p ≤ 2*h)
            (g.piece u h e) hb
        · exact ordinary_sound hc (g.piece u h e) hb) hp ht
      exact hall.resolve_left (fun he => (g.graph u h).distinct he.1)
    · rw [subset_empty.mp (Problem.leaf_iff.mp ha)]
      exact Cross.direct g

theorem interval_sound (f : V → Finset G) (d s : ℕ) (b : Block X C d) :
    b.Sound f (interval f d s b) := by
  induction d generalizing s with
  | zero =>
    intro a ha
    rw [interval] at ha
    exact Realizes.link b.fits (C.links_pos _) (Problem.leaf_iff.mp ha)
  | succ d ih =>
    intro a ha
    rw [interval] at ha
    split at ha
    · rename_i hb
      obtain ⟨z,hz,hm,hsub⟩ := stage_sound (child:=interval f d) ih b.start
        le_rfl (b.full hb) ha
      refine ⟨z,?_,?_,hsub⟩
      · simp only [Block.full,Nat.cast_zero,zero_mul,add_zero,Nat.cast_mul] at hz
        rw [C.unit_succ]
        exact hz.trans_eq (by ring)
      · exact (Nat.le_add_left _ _).trans (hm.trans (C.price_end d))
    · rw [subset_empty.mp (Problem.leaf_iff.mp ha)]
      exact Realizes.link b.fits (C.links_pos _) (empty_subset _)

theorem sound {r : V} (ha : (problem X C f r).family.can a) :
    Realizes X f r r (32*C.M) (2*C.M) a := by
  apply (interval_sound f _ _ (rootBlock X C r) a ha).mono _ (C.links_lt C.D).le Subset.rfl
  have hd := C.D_pos
  change (C.cap:ℝ) * ((C.M:ℝ) / (C.D:ℝ)^2) ≤ 32*C.M
  rw [Layout.cap]
  push_cast
  exact le_of_eq (by field_simp)

end GroupSteiner.Tour
