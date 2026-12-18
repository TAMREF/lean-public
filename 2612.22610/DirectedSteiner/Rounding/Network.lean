import DirectedSteiner.Rounding.Gamble

/-! Directed networks with nonnegative real arc prices. The terminal
set may include the root. Private sinks are implicit final steps. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


variable {V : Type}

structure Net (V : Type) where
  root : V
  terminals : Finset V
  arcs : Arcs V

structure Cost (V : Type) where
  val : V × V → ℝ
  pos : ∀ e, 0 ≤ val e

namespace Cost
variable (c : Cost V)

def bill (A : Arcs V) := ∑ e ∈ A, c.val e

theorem nonneg (A : Arcs V) : 0 ≤ c.bill A := sum_nonneg (fun _ _ => c.pos _)
theorem mono {A B : Arcs V} (h : A ⊆ B) : c.bill A ≤ c.bill B :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => c.pos _)

theorem union (A B : Arcs V) : c.bill (A ∪ B) ≤ c.bill A + c.bill B := by
  have he : c.bill (A ∪ B) + c.bill (A ∩ B) = c.bill A + c.bill B := sum_union_inter
  exact (le_add_of_nonneg_right (c.nonneg (A ∩ B))).trans_eq he

theorem insert_le (e : V × V) (A : Arcs V) : c.bill (insert e A) ≤ c.val e + c.bill A := by
  rw [← singleton_union]
  exact (c.union _ _).trans_eq (by simp [bill])

def value (x : V × V → ℝ) (A : Arcs V) := ∑ e ∈ A, c.val e*x e

end Cost

theorem concatenate {u v w : V} {A B S : Arcs V} (h : Reach u A v) (p : Reach v B w)
    (ha : A ⊆ S) (hb : B ⊆ S) : Reach u S w := by
  induction p with
  | root => exact h.mono ha
  | step _ he ih => exact .step ih (hb he)

namespace Net

variable (G : Net V)

def Feasible (A : Arcs V) := A ⊆ G.arcs ∧ ∀ t ∈ G.terminals, Reach G.root A t
def Minimal (A : Arcs V) := G.Feasible A ∧ ∀ B, B ⊆ A → G.Feasible B → B = A

inductive Grow (r : V) : Finset V → Arcs V → Prop where
  | root : Grow r {r} ∅
  | add {U A u v} : Grow r U A → u ∈ U → v ∉ U → Grow r (insert v U) (insert (u,v) A)

def Tree (A : Arcs V) := G.Feasible A ∧ ∃ U, Grow G.root U A

namespace Grow
variable {r : V} {U : Finset V} {A : Arcs V}

theorem reached (h : Grow r U A) : ∀ v ∈ U, Reach r A v := by
  induction h with
  | root => intro v hv; rw [mem_singleton] at hv; subst v; exact .root
  | @add U A u v _ hu _ ih =>
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact .step ((ih _ hu).mono (subset_insert ..)) (mem_insert_self ..)
    · exact (ih _ hw).mono (subset_insert ..)

theorem contains (h : Grow r U A) : r ∈ U := by
  induction h with
  | root => simp
  | add _ _ _ ih => exact mem_insert_of_mem ih

theorem ends (h : Grow r U A) : ∀ e ∈ A, e.1 ∈ U ∧ e.2 ∈ U := by
  induction h with
  | root => simp
  | add _ hu _ ih =>
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨mem_insert_of_mem hu,mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ih e he).1,mem_insert_of_mem (ih e he).2⟩

end Grow
end Net
end DirectedSteiner.Rounding
