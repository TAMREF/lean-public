import DirectedSteiner.Lower.FreshTapes
import DirectedSteiner.Lower.ClauseRestriction

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {s : ℕ}
    (D : Formula s → Ω → Bool) (F : Formula s)

def responses (w : Coins s Ω) (i : ℕ) (R : Formula s) : Bool :=
  if h : i < 3*s then vote (s:=s) (D R) (w ⟨i,h⟩) else false

def witness (w : Coins s Ω) : Option (Formula.Assignment s) :=
  let a := answer F (responses D w) (3*s)
  if F.Satisfies a then some a else none

theorem decision_search (hs : 0 < s)
    (horacle : ∀ R, Tradeoff.Often (fun r => D R r = decide R.Sat)) :
    (∀ w a, witness D F w = some a → F.Satisfies a) ∧
    (F.Sat → 3*Fintype.card (Coins s Ω) ≤
      4*(univ.filter fun w => (witness D F w).isSome).card) := by
  constructor
  · intro w a ha
    unfold witness at ha
    dsimp only at ha
    split at ha
    · rename_i hv
      exact (Option.some.inj ha) ▸ hv
    · contradiction
  · intro hf
    have hm := many_votes hs (fun i => D (queryAt F i)) (fun i => decide (queryAt F i).Sat)
      (fun i => horacle (queryAt F i))
    apply hm.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro w hw
    have hcorrect (i : Fin (3*s)) :
        responses D w i.val (queryAt F i) = decide (queryAt F i).Sat := by
      rw [responses,dite_eq_left i.isLt]
      exact (mem_filter.mp hw).2 i
    have hsatisfy := reconstruct F hf (responses D w) hcorrect
    exact mem_filter.mpr ⟨mem_univ _,by simp [witness,hsatisfy]⟩

end DirectedSteiner.SAT.Decide
