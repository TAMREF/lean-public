import DirectedSteiner.Reopt.Plan

/-! Physical vertices have an absolute layer and a tag. Before the exit the tag names the source, in the middle it names a private transition, and after the entrance it names the destination. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T) (K : ℕ)

abbrev Tag (X A : Type) := (Fin 3 × X) ⊕ A
abbrev Vertex := Fin (P.base K P.height + 1) × Tag X A
abbrev Wire := P.Vertex K × P.Vertex K

def mark (i : ℕ) (t : Tag X A) : P.Vertex K :=
  (⟨min i (P.base K P.height),Nat.lt_succ_of_le (min_le_right ..)⟩,t)

def hub (x : X) := P.mark K (P.base K (P.rank x)) (.inl (0,x))

def symbol (e : A) (i : ℕ) : Tag X A :=
  if i = 0 then .inl (0,P.src e)
  else if i = P.len K e then .inl (0,P.dst e)
  else if i ≤ P.outward e then .inl (1,P.src e)
  else if P.len K e ≤ i + P.inward e then .inl (2,P.dst e)
  else .inr e

def point (e : A) (i : ℕ) :=
  P.mark K (P.base K (P.rank (P.src e)) + i) (P.symbol K e i)

def wire (e : A) (i : ℕ) : P.Wire K := (P.point K e i,P.point K e (i+1))

theorem hub_inj : Function.Injective (P.hub K) := by
  intro x y h
  exact (Prod.mk.inj (Sum.inl.inj (congrArg Prod.snd h))).2

@[simp] theorem first (e : A) : P.point K e 0 = P.hub K (P.src e) := by
  simp [point,symbol,hub]

theorem private_tag {e : A} {i : ℕ} (hl : P.outward e < i)
    (hu : i + P.inward e < P.len K e) : P.symbol K e i = .inr e := by
  rw [symbol,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem split_tag {e : A} {i : ℕ} (hp : 0 < i) (hl : i ≤ P.outward e) :
    P.symbol K e i = .inl (1,P.src e) := by
  have := P.room K e
  rw [symbol,ite_eq_right hp.ne',ite_eq_right (by omega),ite_eq_left hl]

theorem merge_tag {e : A} {i : ℕ} (hu : i < P.len K e) (hl : P.len K e ≤ i + P.inward e) :
    P.symbol K e i = .inl (2,P.dst e) := by
  have := P.room K e
  rw [symbol,ite_eq_right (by omega),ite_eq_right hu.ne,ite_eq_right (by omega),ite_eq_left hl]

theorem hub_position {e : A} {i : ℕ} {x : X} (h : P.point K e i = P.hub K x) :
    (i = 0 ∧ P.src e = x) ∨ (i = P.len K e ∧ P.dst e = x) := by
  have hs : P.symbol K e i = .inl (0,x) := congrArg Prod.snd h
  unfold symbol at hs
  split at hs
  · exact .inl ⟨by assumption,(Prod.mk.inj (Sum.inl.inj hs)).2⟩
  split at hs
  · exact .inr ⟨by assumption,(Prod.mk.inj (Sum.inl.inj hs)).2⟩
  split at hs
  · simp at hs
  split at hs <;> simp at hs

variable {P K} {e f : A} {i j : ℕ}

theorem Ordered.end_point (h : P.Ordered) (K : ℕ) (he : P.active e) :
    P.point K e (P.len K e) = P.hub K (P.dst e) := by
  have h0 : P.len K e ≠ 0 := by have := P.room K e; omega
  rw [point,symbol,ite_eq_right h0,ite_eq_left rfl,hub,h.step e he,base]
  rfl

theorem Ordered.point_time (h : P.Ordered) (he : P.active e) (hi : i ≤ P.len K e) :
    (P.point K e i).1.val = P.base K (P.rank (P.src e)) + i := by
  apply min_eq_left
  apply le_trans _ ((P.increasing K).monotone (h.last (P.dst e)))
  rw [h.step e he,base]
  exact Nat.add_le_add_left hi _

theorem sync (P : Plan X A T) (K : ℕ) {r s : ℕ} (hi : i < P.duration K r)
    (hj : j < P.duration K s) (he : P.base K r + i = P.base K s + j) : r = s ∧ i = j := by
  have lt (a b : ℕ) (ha : a < b) : P.base K a + P.duration K a ≤ P.base K b := by
    rw [← base]
    exact (P.increasing K).monotone ha
  rcases lt_trichotomy r s with h|h|h
  · have := lt _ _ h; omega
  · subst s; exact ⟨rfl,by omega⟩
  · have := lt _ _ h; omega

theorem Ordered.start_sync (h : P.Ordered) (he : P.active e) (hf : P.active f)
    (hi : i < P.len K e) (hj : j < P.len K f) (eq : P.point K e i = P.point K f j) :
    P.rank (P.src e) = P.rank (P.src f) ∧ i = j := by
  have ht := congrArg (fun p : P.Vertex K => p.1.val) eq
  rw [h.point_time he hi.le,h.point_time hf hj.le] at ht
  exact P.sync K hi hj ht

theorem Ordered.end_sync (h : P.Ordered) (he : P.active e) (hf : P.active f)
    (hi : i < P.len K e) (hj : j < P.len K f)
    (eq : P.point K e (i+1) = P.point K f (j+1)) :
    P.rank (P.src e) = P.rank (P.src f) ∧ i = j := by
  have ht := congrArg (fun p : P.Vertex K => p.1.val) eq
  rw [h.point_time he hi,h.point_time hf hj] at ht
  exact P.sync K hi hj (by omega)

end Plan
end DirectedSteiner.Reopt
