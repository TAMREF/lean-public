import DirectedSteiner.Rounding.Packet

/-! Conditional expectation with the quadratic miss majorant. Once a
label is hit its last steps in all later trials can be dropped. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


variable {V : Type} {G : Net V} {c : Cost V} {r : ℝ} {g : Gamble V}

def missRate (r : ℝ) := 1-1/r

theorem rate_range (hr : 1 ≤ r) : 0 ≤ missRate r ∧ missRate r ≤ 1 := by
  have hp := zero_lt_one.trans_le hr
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)),
    sub_le_self _ (by positivity)⟩

structure Regular (G : Net V) (c : Cost V) (r : ℝ) (g : Gamble V) : Prop where
  sound : ∀ a, g.Possible a → a.Good G c G.root ∅
  pos : ∀ i, 0 ≤ g.mean.price i
  first : ∀ t ∈ G.terminals, g.mean.first t = 1
  second : ∀ t ∈ G.terminals, g.mean.second t ≤ r

def remain (a : Packet V) (S : Finset V) := S.filter (fun t => a.score t = 0)

def choose (r : ℝ) (S : Finset V) (d : V → ℝ) (g : Gamble V) :=
  g.fix (Moment.charge r S d)

theorem choose_good (h : Regular G c r g) (S : Finset V) (d : V → ℝ) :
    (choose r S d g).Good G c G.root ∅ :=
  h.sound _ (g.fixed _ (Moment.charge_affine r S d)).1

theorem actual (a : Packet V) (r : ℝ) (S : Finset V) (d : V → ℝ)
    (hd : ∀ t ∈ S, 0 ≤ d t) :
    a.amount S + ∑ t ∈ remain a S, d t ≤ Moment.charge r S d a.stats := by
  rw [Packet.amount,remain,sum_filter,add_assoc,← sum_add_distrib,Moment.charge]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro t ht
  apply add_le_add le_rfl
  rw [Packet.square]
  split
  · rename_i he; simp [he]
  · exact mul_nonneg (hd _ ht) (sq_nonneg _)

theorem fix_bound (h : Regular G c r g) (hr : 1 ≤ r) {S : Finset V} (hs : S ⊆ G.terminals)
    {d : V → ℝ} (hd : ∀ t, 0 ≤ d t) :
    let a := choose r S d g
    c.bill (a.take S) + ∑ t ∈ remain a S, d t ≤
      g.mean.price none + ∑ t ∈ S, (g.mean.price (some t) + missRate r*d t) := by
  let a := choose r S d g
  calc
    _ ≤ a.amount S + ∑ t ∈ remain a S, d t := add_le_add (choose_good h S d |>.cost S) le_rfl
    _ ≤ _ := actual a r S d (fun t _ => hd t)
    _ ≤ _ := (g.fixed _ (Moment.charge_affine r S d)).2
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro t ht
      apply add_le_add le_rfl
      rw [mul_comm (missRate r)]
      exact mul_le_mul_of_nonneg_left (Moment.miss_bound (zero_lt_one.trans_le hr)
        (h.first t (hs ht)) (h.second t (hs ht))) (hd t)

end DirectedSteiner.Rounding
