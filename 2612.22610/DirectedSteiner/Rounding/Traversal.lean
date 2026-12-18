import DirectedSteiner.Rounding.Visits
import DirectedSteiner.Rounding.GKR

/-! The binary implementation of a sibling bundle adds at most n+2 levels per directed step. The whole fixing traversal costs n^j times a polynomial. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type} [Fintype V]

theorem Allocation.draw_size (a : Allocation V) (G : Net V) (c : Cost V)
    (d : ℕ) (w : List V) :
    (a.draw G c d w).nodes + 3 ≤ 6*(d+1)*Fintype.card V^d ∧
    (a.draw G c d w).height ≤ 1+d*(Fintype.card V+2) := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨G.root⟩
  induction d generalizing w with
  | zero => simp [draw,Gamble.nodes,Gamble.height]
  | succ d ih =>
    let f (v : V) := Gamble.gate (a.cap (v::w)) (a.cap w) (a.draw G c d (v::w))
    have he (v : V) : (f v).nodes ≤ 6*(d+1)*n^d-1 ∧ (f v).height ≤ 1+d*(n+2)+1 := by
      obtain ⟨hx,hy⟩ := ih (v::w)
      unfold f
      rw [(Gamble.gate_shape ..).1,(Gamble.gate_shape ..).2]
      unfold n
      omega
    obtain ⟨hs,hh⟩ := Gamble.bundle_shape univ (by omega) he
    rw [card_univ] at hs hh
    change _ ≤ 1+n*(6*(d+1)*n^d-1+1) at hs
    rw [Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))] at hs
    rw [draw,Gamble.enter,Gamble.nodes,Gamble.nodes,Gamble.height,Gamble.height]
    constructor
    · have hu : 6 ≤ 6*n^(d+1) := Nat.le_mul_of_pos_right _ (by positivity)
      have heq : 6*(d+1+1)*n^(d+1) = 6*n^(d+1)+n*(6*(d+1)*n^d) := by
        rw [pow_succ]; ring
      change 1 + (Gamble.bundle univ f).nodes + 1 + 3 ≤ 6*(d+1+1)*n^(d+1)
      omega
    · change max 1 (Gamble.bundle univ f).height + 1 ≤ 1+(d+1)*(n+2)
      rw [Nat.succ_mul]
      unfold n at *
      omega

theorem Allocation.work (a : Allocation V) (G : Net V) (c : Cost V) (j : ℕ) :
    (a.experiment G c j).visits ≤
      (6*(j+1)*(1+j*(Fintype.card V+2)))*Fintype.card V^j := by
  apply (Gamble.visit_bound _).trans
  obtain ⟨hs,hh⟩ := a.draw_size G c j []
  apply (Nat.mul_le_mul ((Nat.le_add_right ..).trans hs) hh).trans_eq
  ring

end DirectedSteiner.Rounding
