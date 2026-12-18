import DirectedSteiner.Lower.CubeMoment
import DirectedSteiner.Lower.FiberInverse

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

theorem lift_fiber [NeZero m] [Fact p.Prime] (hp : b < p)
    (w : Key b m) (r : ZMod m) (h : ¬ p ∣ (gram d w r).det.natAbs) :
    ∃ a : Joint b p, Fiber w d r a := by
  obtain ⟨σ,hσ⟩ := balanced_weights w r h
  choose a ha using fun x : Cube b => slice_exists hp (carry w x) (carry_eq w x).1
  refine ⟨fun x y => σ x * a x y,?_,?_,?_⟩
  · intro x y hn
    change σ x * a x y = 0
    by_cases hx : hash w x = r
    · have hy : weight y ≠ carry w x := by
        intro he
        exact hn ((level_eq w x y he).trans (congrArg (level w) hx))
      rw [(ha x).2.1 y hy,mul_zero]
    · rw [hσ.1 x hx,zero_mul]
  · intro x y e
    exact congrArg (σ x * ·) ((ha x).2.2 y e)
  · intro S hS
    apply Eq.trans _ (hσ.2 S hS)
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul,← mul_sum,(ha x).1,mul_one]

end DirectedSteiner.Fixed.Odd.Construction
