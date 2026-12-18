import DirectedSteiner.Rounding.Bundle

/-! Traversal counts for the syntax used by conditional fixing. Charge a full summary traversal at each visited choice or product, even when values could be reused. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Gamble
variable {V I : Type}

def nodes : Gamble V → ℕ
  | .pure _ => 1
  | .joint a b | .mix _ _ _ a b => a.nodes + b.nodes + 1

def height : Gamble V → ℕ
  | .pure _ => 1
  | .joint a b | .mix _ _ _ a b => max a.height b.height + 1

def visits : Gamble V → ℕ
  | .pure _ => 1
  | .joint a b => a.visits + b.visits + (a.nodes + b.nodes + 1)
  | .mix _ _ _ a b => max a.visits b.visits + (a.nodes + b.nodes + 1)

theorem shape (a : Gamble V) : 1 ≤ a.height ∧ 1 ≤ a.nodes := by
  cases a <;> rw [height,nodes] <;> omega

theorem visit_bound (a : Gamble V) : a.visits ≤ a.nodes * a.height := by
  induction a with
  | pure => exact le_rfl
  | joint a b ha hb | mix _ _ _ a b ha hb =>
    have h₁ := ha.trans (Nat.mul_le_mul_left a.nodes (le_max_left a.height b.height))
    have h₂ := hb.trans (Nat.mul_le_mul_left b.nodes (le_max_right a.height b.height))
    rw [visits,nodes,height,Nat.mul_succ,add_mul,add_mul]
    omega

theorem gate_shape (a : Gamble V) (x u : ℝ) :
    (gate x u a).nodes = a.nodes + 2 ∧ (gate x u a).height = a.height + 1 := by
  simp only [gate,select,skip,nodes,height,max_eq_left a.shape.1]
  exact ⟨trivial,trivial⟩

theorem all_shape {f : I → Gamble V} (L : List I) {b d : ℕ} (hd : 1 ≤ d)
    (h : ∀ i, (f i).nodes ≤ b ∧ (f i).height ≤ d) :
    (allOf f L).nodes ≤ 1+L.length*(b+1) ∧ (allOf f L).height ≤ d+L.length := by
  induction L with
  | nil => simp [allOf,skip,nodes,height,hd]
  | cons i l ih =>
    have hi := h i
    rw [allOf,nodes,height,List.length_cons,Nat.succ_mul]
    omega

theorem bundle_shape {f : I → Gamble V} (S : Finset I) {b d : ℕ} (hd : 1 ≤ d)
    (h : ∀ i, (f i).nodes ≤ b ∧ (f i).height ≤ d) :
    (bundle S f).nodes ≤ 1+S.card*(b+1) ∧ (bundle S f).height ≤ d+S.card := by
  simpa [bundle] using all_shape S.toList hd h

end Gamble
end DirectedSteiner.Rounding
