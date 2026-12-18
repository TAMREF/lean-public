import DirectedSteiner.Rounding.Prune

/-! A compressed rooted tree. Every vertex of the binary expression
has an entering path, possibly a wait. The leaves are original terminal
vertices with the last free sink step implicit. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


variable {V : Type}

structure Leg (V : Type) where
  src : V
  dst : V
  path : Arcs V
  connects : Reach src path dst

namespace Leg

def wait (v : V) : Leg V := ⟨v,v,∅,.root⟩
def single (v w : V) : Leg V := ⟨v,w,{(v,w)},.step .root (mem_singleton_self _)⟩
def extend (e : Leg V) (v : V) : Leg V :=
  ⟨e.src,v,insert (e.dst,v) e.path,.step (e.connects.mono (subset_insert ..)) (mem_insert_self ..)⟩

end Leg

inductive Canopy (V : Type) where
  | leaf (e : Leg V)
  | fork (e : Leg V) (a b : Canopy V)

namespace Canopy

def stem : Canopy V → Leg V
  | leaf e => e
  | fork e _ _ => e

def root (t : Canopy V) := t.stem.src

def sites : Canopy V → Finset V
  | leaf e => {e.dst}
  | fork _ a b => a.sites ∪ b.sites

def proper : Canopy V → Prop
  | leaf _ => True
  | fork e a b => a.proper ∧ b.proper ∧ a.root = e.dst ∧ b.root = e.dst ∧
      Disjoint a.sites b.sites

def legs : Canopy V → List (Leg V)
  | leaf e => [e]
  | fork e a b => e :: (a.legs ++ b.legs)

def size : Canopy V → ℕ
  | leaf _ => 1
  | fork _ a b => a.size + b.size

def load (t : Canopy V) (x : V × V) :=
  (t.legs.map (fun e => if x ∈ e.path then 1 else 0)).sum

theorem load_leaf (e : Leg V) (x : V × V) :
    (leaf e).load x = if x ∈ e.path then 1 else 0 := by simp [load,legs]

theorem load_fork (e : Leg V) (a b : Canopy V) (x : V × V) :
    (fork e a b).load x = (if x ∈ e.path then 1 else 0) + (a.load x + b.load x) := by
  simp [load,legs]

theorem size_pos (t : Canopy V) : 0 < t.size := by
  induction t with
  | leaf => exact Nat.one_pos
  | fork _ _ _ ha hb => rw [size]; omega

theorem compressed (t : Canopy V) : t.legs.length + 1 = 2*t.size := by
  induction t with
  | leaf => rfl
  | fork _ _ _ ha hb => simp only [legs,List.length_cons,List.length_append,size]; omega

theorem labels {t : Canopy V} (ht : t.proper) : t.sites.card = t.size := by
  induction t with
  | leaf => simp [sites,size]
  | fork e a b ha hb =>
    obtain ⟨hx,hy,_,_,hd⟩ := ht
    rw [sites,card_union_of_disjoint hd,ha hx,hb hy,size]

def Thin (t : Canopy V) (A : Arcs V) := ∀ x, t.load x ≤ if x ∈ A then 1 else 0

theorem Thin.subset {t : Canopy V} {A B : Arcs V} (h : t.Thin A) (hs : A ⊆ B) :
    t.Thin B := by
  intro x
  apply (h x).trans
  split
  · rename_i hx; rw [ite_eq_left (hs hx)]
  · exact Nat.zero_le _

theorem member_le {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|he
    · omega
    · have := ih he; omega

theorem Thin.legal {t : Canopy V} {A : Arcs V} (h : t.Thin A)
    {e : Leg V} (he : e ∈ t.legs) : e.path ⊆ A := by
  intro x hx
  by_contra hn
  have hp := h x
  rw [ite_eq_right hn] at hp
  have hl : 0 < t.load x := by
    unfold load
    exact member_le (x:=1) (List.mem_map.mpr ⟨e,he,ite_eq_left hx⟩)
  omega

end Canopy
end DirectedSteiner.Rounding
