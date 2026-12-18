import DirectedSteiner.Rounding.Mixture

/-! Bound variance through an entire joint node before spending one
unit of depth. Binary associations of a many-child joint cost nothing. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Gamble
variable {V : Type}

/-- The two inequalities are multiplied by the probability u of arriving
at the node. M t is the unconditional descendant mass of label t. -/
structure Score (g : Gamble V) (r u : ℝ) (M : V → ℝ) : Prop where
  first : ∀ t, u*g.mean.first t = M t
  second : ∀ t, u*g.mean.second t ≤ r*M t

structure Variance (g : Gamble V) (r u : ℝ) (M : V → ℝ) : Prop where
  first : ∀ t, u*g.mean.first t = M t
  second : ∀ t, u*(g.mean.second t - g.mean.first t^2) ≤ r*M t

variable {r u x : ℝ} {M N : V → ℝ} {a b : Gamble V}

theorem Score.regular {G : Net V} {c : Cost V} (h : a.Score r 1 M)
    (hp : a.Nonneg) (hl : a.Links G c G.root ∅) (hm : ∀ t ∈ G.terminals, M t = 1) :
    Regular G c r a := by
  refine ⟨hl,hp,fun t ht => ?_,fun t ht => ?_⟩
  · simpa [hm t ht] using h.first t
  · simpa [hm t ht] using h.second t

theorem Score.mix (ha : a.Score r x M) (hb : b.Score r (u-x) N) (hx : 0 ≤ x)
    (hu : x ≤ u) : (select x u a b).Score r u (M+N) := by
  constructor
  · intro t
    have h := average hx hu a b (f:=fun m => m.first t) (fun _ _ _ => rfl)
    exact h.trans (congrArg₂ (· + ·) (ha.first t) (hb.first t))
  · intro t
    have h := average hx hu a b (f:=fun m => m.second t) (fun _ _ _ => rfl)
    rw [Pi.add_apply,mul_add]
    exact h.trans_le (add_le_add (ha.second t) (hb.second t))

theorem zero_score : (skip V).Score r u 0 := by
  constructor <;> intro t <;> simp [skip,mean,Packet.stats,Packet.empty]

theorem Score.gate (ha : a.Score r x M) (hx : 0 ≤ x) (hu : x ≤ u) :
    (Gamble.gate x u a).Score r u M := by
  have he := ha.mix zero_score hx hu
  rw [add_zero] at he
  exact he

theorem Score.accumulate (ha : a.Score r u M) (hu : 0 ≤ u) : a.Variance r u M := by
  refine ⟨ha.first,fun t => ?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hu).trans (ha.second t)

theorem Variance.join (ha : a.Variance r u M) (hb : b.Variance r u N) :
    (a.joint b).Variance r u (M+N) := by
  constructor
  · intro t
    rw [mean,Moment.joint,mul_add,ha.first,hb.first,Pi.add_apply]
  · intro t
    rw [mean,Moment.joint,Pi.add_apply]
    linarith only [ha.second t,hb.second t]

theorem Variance.result (h : a.Variance r u M) (hu : 0 ≤ u)
    (hm : ∀ t, 0 ≤ M t ∧ M t ≤ u) : a.Score (r+1) u M := by
  refine ⟨h.first,fun t => ?_⟩
  have he := h.first t
  have hs : u*a.mean.first t^2 ≤ M t := by
    rcases hu.eq_or_lt with hz|hp
    · rw [← hz,zero_mul]; exact (hm t).1
    · have hi : a.mean.first t ≤ 1 := by
        apply le_of_mul_le_mul_left _ hp
        rw [he,mul_one]; exact (hm t).2
      rw [sq,← mul_assoc,he]
      exact mul_le_of_le_one_right (hm t).1 hi
  linarith only [h.second t,hs]

theorem leaf_score {z : V → ℝ} {a : Packet V} (h : ∀ t, u*a.score t = z t)
    (hb : ∀ t, 0 ≤ z t ∧ a.score t ≤ 1) : (pure a).Score 1 u z := by
  refine ⟨h,fun t => ?_⟩
  change u*a.score t^2 ≤ 1*z t
  rw [sq,← mul_assoc,h,one_mul]
  exact mul_le_of_le_one_right (hb t).1 (hb t).2

end Gamble
end DirectedSteiner.Rounding
