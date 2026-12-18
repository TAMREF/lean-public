import DirectedSteiner.Rounding.Paths
import Mathlib.Algebra.BigOperators.Pi

/-! A linear system on endpoint sequences. The per-layer load constraint strengthens the two aggregated load bounds. Leaf capacity equals leaf mass. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type}

structure Allocation (V : Type) where
  cap : List V → ℝ
  mass : List V → V → ℝ

variable [Fintype V]

namespace Allocation

structure Rules (a : Allocation V) (G : Net V) (j : ℕ) : Prop where
  top : a.cap [] = 1
  unit : ∀ t ∈ G.terminals, a.mass [] t = 1
  bounds : ∀ p : List V, p.length ≤ j → 0 ≤ a.cap p ∧ ∀ t, 0 ≤ a.mass p t ∧ a.mass p t ≤ a.cap p
  child : ∀ p : List V, p.length < j → ∀ v, a.cap (v::p) ≤ a.cap p
  add : ∀ p : List V, p.length < j → a.mass p = ∑ v : V, a.mass (v::p)
  leaf : ∀ p : List V, p.length = j → ∀ t,
    a.mass p t = if t = atEnd G.root p then a.cap p else 0
  labels : ∀ p : List V, p.length ≤ j → ∀ t ∉ G.terminals, a.mass p t = 0

def Live (a : Allocation V) (G : Net V) (j : ℕ) :=
  ∀ i, i < j → ∀ w ∈ words V (i+1), 0 < a.cap w →
    Reach (fromEnd G.root w) G.arcs (atEnd G.root w)

def delta (G : Net V) (c : Cost V) (w : List V) :=
  G.dist c (fromEnd G.root w) (atEnd G.root w)

def layer (a : Allocation V) (G : Net V) (c : Cost V) (i : ℕ) :=
  ∑ w ∈ words V (i+1), a.cap w * delta G c w

def price (j : ℕ) (q : ℝ) (i : ℕ) := if i+1 = j then q else 1

def phi (a : Allocation V) (G : Net V) (c : Cost V) (j : ℕ) (q : ℝ) :=
  ∑ i ∈ range j, price j q i * a.layer G c i

end Allocation

structure Copy (V : Type) extends Allocation V where
  flow : List V → Vector V

namespace Copy

structure Constraints (C : Copy V) (G : Net V) (x : Vector V) (S : Shape) : Prop where
  rules : C.toAllocation.Rules G S.levels
  routes : ∀ i, i < S.levels → ∀ w ∈ words V (i+1),
    G.Flow (fromEnd G.root w) (atEnd G.root w) (C.cap w) (C.flow w)
  loads : ∀ i, i < S.levels → ∀ e ∈ G.arcs,
    ∑ w ∈ words V (i+1), C.flow w e ≤ 2 * (S.arity i : ℝ) * x e

variable {C : Copy V} {G : Net V} {x : Vector V} {S : Shape}

theorem Constraints.live (h : C.Constraints G x S) :
    C.toAllocation.Live G S.levels :=
  fun i hi w hw => (h.routes i hi w hw).reachable

theorem Constraints.layer (h : C.Constraints G x S) (c : Cost V)
    {i : ℕ} (hi : i < S.levels) :
    C.toAllocation.layer G c i ≤ 2 * (S.arity i : ℝ) * c.value x G.arcs :=
  G.charge c (fromEnd G.root) (atEnd G.root) C.cap C.flow _ (h.routes i hi) (h.loads i hi)

end Copy

namespace Paths
variable {G : Net V} {A : Arcs V} {S : Shape} (H : Paths G A S)

def used (w : List V) := ∃ v ∈ G.terminals, H.node w.length v = w

def assign : Allocation V where
  cap w := if H.used w then 1 else 0
  mass w v := if v ∈ G.terminals ∧ H.node w.length v = w then 1 else 0

omit [Fintype V] in
theorem next (i : ℕ) (t : V) :
    H.node (i+1) t = atEnd G.root (H.node (i+1) t) :: H.node i t := by
  have h := H.prev i t
  have h' := H.length (i+1) t
  cases e : H.node (i+1) t with
  | nil => rw [e] at h'; simp at h'
  | cons v w =>
    rw [e,List.tail_cons] at h
    rw [h,atEnd]

omit [Fintype V] in
theorem through (p : List V) (v t : V) :
    H.node (p.length+1) t = v::p ↔
    atEnd G.root (H.node (p.length+1) t) = v ∧ H.node p.length t = p := by
  constructor
  · intro h
    exact ⟨by rw [h,atEnd],by rw [← H.prev,h,List.tail_cons]⟩
  · rintro ⟨he,ht⟩
    exact (H.next p.length t).trans (by rw [he,ht])

theorem rules (ht : G.terminals.Nonempty) : H.assign.Rules G S.levels := by
  constructor
  · obtain ⟨v,hv⟩ := ht
    exact ite_eq_left (show H.used [] from ⟨v,hv,H.start _⟩)
  · intro t ht
    exact ite_eq_left ⟨ht,H.start _⟩
  · intro p _
    simp only [assign]
    constructor
    · split <;> norm_num
    · intro t
      split
      · rename_i h; rw [ite_eq_left (show H.used p from ⟨t,h⟩)]; norm_num
      · split <;> norm_num
  · intro p _ v
    simp only [assign]
    split
    · rename_i h
      obtain ⟨t,ht,he⟩ := h
      rw [List.length_cons] at he
      rw [ite_eq_left (show H.used p from ⟨t,ht,((H.through p _ _).mp he).2⟩)]
    · split <;> norm_num
  · intro p _
    ext t
    simp only [assign,List.length_cons,H.through]
    by_cases ha : t ∈ G.terminals
    · by_cases hb : H.node p.length t = p <;> simp [ha,hb]
    · simp [ha]
  · intro p hp t
    have he : ∀ v ∈ G.terminals, H.node p.length v = p → v = atEnd G.root p := by
      intro v hv hv'
      rw [hp] at hv'
      exact (H.finish v hv).symm.trans (by rw [hv'])
    by_cases hu : H.used p
    · obtain ⟨v,hv,hp'⟩ := hu
      have hx := he v hv hp'
      change (if t ∈ G.terminals ∧ H.node p.length t = p then (1:ℝ) else 0) = _
      rw [show H.assign.cap p = 1 from ite_eq_left (show H.used p from ⟨v,hv,hp'⟩),← hx]
      by_cases h : t = v
      · subst t; simp [hv,hp']
      · rw [ite_eq_right h,ite_eq_right (fun ht => h ((he _ ht.1 ht.2).trans hx.symm))]
    · simp only [assign,ite_eq_right hu,ite_self]
      exact ite_eq_right (fun h => hu ⟨t,h⟩)
  · intro p _ t ht; simp [assign,ht]

end Paths
end DirectedSteiner.Rounding
