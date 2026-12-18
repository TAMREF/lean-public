import DirectedSteiner.Reopt.Sharing

/-! The unit graph has one wire per pair of consecutive positions, sharing coincident wires. Its height and the number of placeholder vertices have explicit polynomial bounds. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T) (K : ℕ)

def path (e : A) := (range (P.len K e)).image (P.wire K e)
def expand (D : Finset A) := D.biUnion (P.path K)
def collapse (F : Finset (P.Wire K)) :=
  univ.filter (fun e => P.active e ∧ P.path K e ⊆ F)
def validWire (w : P.Wire K) := ∃ e, P.active e ∧ w ∈ P.path K e

theorem in_path {w : P.Wire K} {e : A} :
    w ∈ P.path K e ↔ ∃ i < P.len K e, P.wire K e i = w := by
  simp [path]

theorem in_collapse {F : Finset (P.Wire K)} {e : A} :
    e ∈ P.collapse K F ↔ P.active e ∧ P.path K e ⊆ F := by
  simp [collapse]

theorem collapsed (F : Finset (P.Wire K)) : P.Valid (P.collapse K F) :=
  fun _ h => ((P.in_collapse K).mp h).1

theorem inside (F : Finset (P.Wire K)) : P.expand K (P.collapse K F) ⊆ F :=
  biUnion_subset.mpr (fun _ h => ((P.in_collapse K).mp h).2)

theorem path_le (e : A) : (P.path K e).card ≤ P.len K e := card_image_le.trans_eq (card_range _)

variable {P K} {D : Finset A} {F : Finset (P.Wire K)}
namespace Ordered
variable (h : P.Ordered)

def graph (h : P.Ordered) (K : ℕ) : Layered (P.Vertex K) T where
  root := P.hub K P.root
  term := ⟨fun t => P.hub K (P.term t),(P.hub_inj K).comp P.term.injective⟩
  height := P.base K P.height
  rank := fun x => x.1.val
  link := fun x y => P.validWire K (x,y)
  price _ := 1
  start := by simp [hub,mark,h.start,base]
  finish := by intro t; simp [hub,mark,h.endpt]
  last := fun x => Nat.le_of_lt_succ x.1.isLt
  up := by
    intro x y hxy
    obtain ⟨e,he,hr⟩ := hxy
    obtain ⟨i,hi,hw⟩ := (P.in_path K).mp hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
    rw [h.point_time he hi,h.point_time he hi.le]
    rfl

theorem expanded (K : ℕ) (hd : P.Valid D) : (h.graph K).Valid (P.expand K D) := by
  intro x y hxy
  obtain ⟨e,he,hw⟩ := mem_biUnion.mp hxy
  exact ⟨_,hd e he,hw⟩

theorem unit_cost (F : Finset (P.Wire K)) : (h.graph K).cost F = F.card := by
  change (∑ _ ∈ F, 1) = F.card
  simp

theorem vertices [Fintype X] (K : ℕ) :
    Fintype.card (P.Vertex K) =
      (P.base K P.height + 1) * (3*Fintype.card X + Fintype.card A) := by
  simp [Vertex,Tag,Fintype.card_prod,Fintype.card_sum]

theorem time_le (P : Plan X A T) (K B d : ℕ) (hb : ∀ i, P.toll i ≤ B) :
    P.base K d ≤ d*(P.slack+K*B) := by
  induction d with
  | zero => simp [base]
  | succ d ih =>
    rw [base,Nat.succ_mul,duration]
    exact Nat.add_le_add ih (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hb d)) _)

include h in
theorem lift (hd : P.Valid D) (K : ℕ) {x : X} (hr : P.Arrive D x) :
    Reach (P.hub K P.root) (P.expand K D) (P.hub K x) := by
  induction hr with
  | root => exact .root
  | @step e _ he ih =>
    have path : ∀ i ≤ P.len K e, Reach (P.hub K P.root) (P.expand K D) (P.point K e i) := by
      intro i hi
      induction i with
      | zero => rw [first]; exact ih
      | succ i jh =>
        exact .step (jh (by omega)) (mem_biUnion.mpr ⟨e,he,(P.in_path K).mpr ⟨i,hi,rfl⟩⟩)
    rw [← h.end_point K (hd e he)]
    exact path _ le_rfl

theorem expand_spans (K : ℕ) (hd : P.Valid D) (hs : P.Spans D) :
    (h.graph K).Spans (P.expand K D) := fun t => h.lift hd K (hs t)

end Ordered
end Plan
end DirectedSteiner.Reopt
