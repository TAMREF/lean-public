import DirectedSteiner.Rounding.Repair

/-! A selected packet connects its required endpoints and the active
labels on which it scores. Combining packets uses only arc union. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Packet
variable {V : Type} {G : Net V} {c : Cost V} {r z : V} {Y Z : Finset V}

def amount (a : Packet V) (S : Finset V) := a.price none + ∑ t ∈ S, a.price (some t)

structure Good (a : Packet V) (G : Net V) (c : Cost V) (u : V) (Y : Finset V) : Prop where
  legal : ∀ S, a.take S ⊆ G.arcs
  required : ∀ S, ∀ v ∈ Y, Reach u (a.take S) v
  hits : ∀ S, ∀ t ∈ S, a.score t ≠ 0 → Reach u (a.take S) t
  cost : ∀ S, c.bill (a.take S) ≤ a.amount S

theorem empty_good : (empty V).Good G c r ∅ := by
  constructor <;> simp [empty,amount,Cost.bill]

theorem amount_add (a b : Packet V) (S : Finset V) :
    (a.join b).amount S = a.amount S + b.amount S := by
  simp only [amount,join,sum_add_distrib]
  ring

namespace Good
variable {a b : Packet V}

theorem weaken (ha : a.Good G c r Y) (h : Z ⊆ Y) : a.Good G c r Z :=
  { ha with required := fun S v hv => ha.required S v (h hv) }

theorem compose (ha : a.Good G c r Y) (hb : b.Good G c z Z)
    (hz : ∀ S, Reach r (a.take S) z) : (a.join b).Good G c r (Y ∪ Z) := by
  constructor
  · exact fun S => union_subset (ha.legal S) (hb.legal S)
  · intro S v hv
    rcases mem_union.mp hv with h|h
    · exact (ha.required S v h).mono subset_union_left
    · exact concatenate (hz S) (hb.required S v h) subset_union_left subset_union_right
  · intro S t ht he
    by_cases hx : a.score t = 0
    · have hh : b.score t ≠ 0 := by simpa [join,hx] using he
      exact concatenate (hz S) (hb.hits S t ht hh) subset_union_left subset_union_right
    · exact (ha.hits S t ht hx).mono subset_union_left
  · intro S
    rw [amount_add]
    exact (c.union _ _).trans (add_le_add (ha.cost S) (hb.cost S))

theorem both (ha : a.Good G c r Y) (hb : b.Good G c r Z) :
    (a.join b).Good G c r (Y ∪ Z) := ha.compose hb (fun _ => .root)

theorem append (ha : a.Good G c r (insert z Y)) (hb : b.Good G c z Z) :
    (a.join b).Good G c r (Y ∪ Z) :=
  (ha.compose hb (fun S => ha.required S z (mem_insert_self ..))).weaken
    (union_subset_union (subset_insert ..) (Subset.refl _))

end Good

def step (G : Net V) (c : Cost V) (u v : V) : Packet V where
  price i := if i = none then G.dist c u v else 0
  score _ := 0
  take _ := G.route c u v

theorem step_good (h : Reach r G.arcs z) : (step G c r z).Good G c r {z} := by
  refine ⟨fun _ => G.valid_route c r z,?_,?_,?_⟩
  · intro _ v hv
    rw [mem_singleton] at hv
    subst v
    exact (G.route_spec c _ _ h).2.1
  · simp [step]
  · intro S
    simp [step,amount,Net.dist]

def final (G : Net V) (c : Cost V) (u t : V) (q : ℝ) : Packet V where
  price i := if i = some t then G.dist c u t else 0
  score x := if x = t then q else 0
  take S := if t ∈ S then G.route c u t else ∅

theorem final_good (h : Reach r G.arcs z) (q : ℝ) : (final G c r z q).Good G c r ∅ := by
  constructor
  · intro S
    by_cases hs : z ∈ S
    · simpa [final,hs] using G.valid_route c r z
    · simp [final,hs]
  · simp
  · intro S t ht he
    by_cases hx : t = z
    · subst t; simp only [final,ite_eq_left ht]
      exact (G.route_spec c _ _ h).2.1
    · exact (he (ite_eq_right hx)).elim
  · intro S
    by_cases hs : z ∈ S <;> simp [final,hs,amount,Cost.bill,Net.dist]

end Packet
end DirectedSteiner.Rounding
