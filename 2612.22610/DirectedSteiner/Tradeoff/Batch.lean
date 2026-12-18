import DirectedSteiner.Tradeoff.Last
import DirectedSteiner.Tradeoff.Attempt
import DirectedSteiner.Tradeoff.Program

/-! Neither the trial list nor the timeout depends on the two worst-case
bounds. Every run is followed by deterministic verification. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open Filter SAT
namespace Saving

variable {P : Saving} {s l : ℕ}

variable {B : Bounds} (A : Algorithm B)

theorem select (P : Saving) {s : ℕ} (hs : 0 < s ∧ P.cut s ≤ s)
    (i : P.levels s) : Window P s i.val :=
  ⟨hs.1,(member.mp i.property).2.1,(member.mp i.property).2.2,hs.2⟩

def batch (P : Saving) (F : Formula s) (hs : 0 < s ∧ P.cut s ≤ s) :=
  Decision.combine fun i : P.levels s =>
    (P.select hs i).trial.perform F A (some (2^P.cut s))

def solve (P : Saving) : Program :=
  fun s F => if hs : 0 < s ∧ P.cut s ≤ s then P.batch A F hs else Decision.enumerate F

theorem fixed_tapes (P : Saving) (hd : A.Deterministic) : Program.Deterministic (P.solve A) := by
  intro s F
  rw [solve]
  split
  · rename_i hs
    exact Decision.deterministic (fun i => (P.select hs i).trial.deterministic F A hd _)
  · exact inferInstanceAs (Subsingleton Unit)

theorem reaches {t : Pair s} (F : Formula s) (h : P.Covers t B) :
    (t.perform F A (some (2^P.cut s))).Correct F := by
  obtain ⟨_,hk,_,hl,hn,_⟩ := t.sizes F
  obtain ⟨ht,hg⟩ := h _ _ (t.vertices F) hk hn hl
  apply t.correct F A hg
  rintro _ he
  obtain rfl := (Option.some.inj he).symm
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat]
  exact two_mono.monotone ht

theorem correct {C : ℝ} (r : Ready P B s C) (F : Formula s) :
    (P.solve A s F).Correct F := by
  have hs := And.intro r.positive r.short
  rw [solve,dite_eq_left hs,batch]
  obtain ⟨l,hl,w,h⟩ := successful r
  let i : P.levels s := ⟨l,hl⟩
  refine Decision.combine_correct (j:=i) (fun j => (P.select hs j).trial.sound F A _) ?_
  exact reaches A F h

end Saving
end DirectedSteiner.Tradeoff
