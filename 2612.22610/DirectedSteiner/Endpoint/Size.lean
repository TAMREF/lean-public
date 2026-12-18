import DirectedSteiner.Endpoint.Options

/-! The number of expression nodes remains singly exponential in the number of grouped levels. The previous expression size enters the recurrence linearly. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type} [Fintype V] {d s m : ℕ} {Y : Finset V} {v : V}

def volume (n d s m : ℕ) := fan n d ^ (2*2^s*(m+1))

theorem volume_two (n d s m : ℕ) : 2 ≤ volume n d s m :=
  (fan_two n d).trans (Nat.le_pow (by positivity))

theorem volume_step (n d s m : ℕ) :
    2 + fan n d ^ (2^s-1) * (2^s * volume n d s m) ≤ volume n d s (m+1) := by
  let B := fan n d
  have hb := fan_two n d
  have ha : 2^s ≤ B^(2^s) := (Nat.pow_le_pow_left hb s).trans
    (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le hb) Nat.lt_two_pow_self.le)
  have ht : 2 ≤ B^(2^s-1) * (B^(2^s) * volume n d s m) := by
    have h1 : 0 < B := (by decide : 0 < 2).trans_le hb
    exact ((volume_two n d s m).trans
      (Nat.le_mul_of_pos_left _ (by positivity))).trans (Nat.le_mul_of_pos_left _ (by positivity))
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ha)) 2).trans
  apply (Nat.add_le_add ht (le_refl _)).trans
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ hb).trans_eq
  unfold volume
  dsimp only [B]
  rw [← pow_add,← pow_add,← pow_succ']
  exact congrArg _ (by have := Nat.two_pow_pos s; rw [Nat.mul_succ (2*2^s) (m+1)]; omega)

theorem grammar_size (h : Y.card + s*m ≤ d) :
    (grammar s m v Y).size + 1 ≤ volume (Fintype.card V) d s m := by
  induction m generalizing v Y with
  | zero =>
    rw [grammar]
    apply (menu_size (n:=2) (by
      intro a ha
      obtain ⟨w,_,rfl⟩ := in_edges.mp ha
      exact le_rfl)).trans
    have hn := edges_card v Y
    have he : 2 + (edges v Y).card * 2 ≤ fan (Fintype.card V) d := by
      have hle := Nat.le_mul_of_pos_right (Fintype.card V) (by positivity : 0 < 2^d)
      unfold fan
      omega
    exact he.trans (Nat.le_pow (by positivity))
  | succ m ih =>
    rw [Nat.mul_succ] at h
    rw [grammar]
    apply le_trans _ (volume_step (Fintype.card V) d s m)
    refine (menu_size (n:=2^s*volume (Fintype.card V) d s m) ?_).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (option_count _ (by omega))) 2)
    intro a ha
    exact option_size (volume_two ..) (fun _ _ hx => ih (by omega)) ha

end DirectedSteiner.Rounding.Endpoint
