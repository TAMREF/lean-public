import DirectedSteiner.Rounding.Integral
import DirectedSteiner.Rounding.Bundle

/-! The sequence-tree experiment. Its recursive invariant certifies connectivity on positive branches and first and second moments even under a zero-capacity prefix. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Allocation
variable {V : Type} [Fintype V]
open Gamble

def draw (a : Allocation V) (G : Net V) (c : Cost V) : ℕ → List V → Gamble V
  | 0, w => .pure (Packet.final G c (fromEnd G.root w) (atEnd G.root w) 1)
  | d+1, w => enter G c (fromEnd G.root w) (atEnd G.root w)
      (bundle univ (fun v : V => gate (a.cap (v::w)) (a.cap w) (draw a G c d (v::w))))

variable {G : Net V} {a : Allocation V} {j : ℕ}

theorem Live.step (hl : a.Live G j) {w : List V} (hw : w.length ≤ j) (hp : 0 < a.cap w) :
    Reach (fromEnd G.root w) G.arcs (atEnd G.root w) := by
  cases w with
  | nil => exact .root
  | cons v w => exact hl w.length hw _ (in_words.mpr rfl) hp

structure Valid (g : Gamble V) (G : Net V) (c : Cost V) (a : Allocation V)
    (w : List V) (d : ℕ) : Prop where
  score : g.Score (d+1 : ℝ) (a.cap w) (a.mass w)
  pos : g.Nonneg
  links : 0 < a.cap w → g.Links G c (fromEnd G.root w) ∅

theorem Rules.valid (h : a.Rules G j) (hl : a.Live G j) (c : Cost V)
    {d : ℕ} {w : List V} (he : w.length + d = j) :
    Valid (a.draw G c d w) G c a w d := by
  induction d generalizing w with
  | zero =>
    rw [Nat.add_zero] at he
    rw [draw]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.cast_zero,zero_add]
      apply leaf_score
      · intro t; rw [h.leaf w he t]; simp [Packet.final,mul_ite]
      · intro t
        refine ⟨((h.bounds w he.le).2 t).1,?_⟩
        simp only [Packet.final]; split <;> norm_num
    · intro i
      simp only [mean,Packet.stats,Packet.final]
      split
      · exact G.distance_pos ..
      · exact le_rfl
    · intro hp z hz
      cases hz
      exact Packet.final_good (hl.step he.le hp) _
  | succ d ih =>
    have hw : w.length < j := by omega
    have hp := (h.bounds w hw.le).1
    have hm := (h.bounds w hw.le).2
    have hc (v : V) := (h.bounds (v::w) (by simp; omega)).1
    have hi (v : V) := ih (w:=v::w) (by simp; omega)
    rw [draw]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.cast_succ]
      apply Score.enter
      apply Variance.result _ hp hm
      rw [h.add w hw]
      exact bundle_variance hp (fun v _ => (hi v).score.gate (hc v) (h.child w hw v))
    · apply Nonneg.enter
      exact bundle_pos (fun v _ => (hi v).pos.select nonneg_skip _ _)
    · intro hw'
      apply Links.enter _ (hl.step hw.le hw')
      apply bundle_links
      intro v _
      exact Links.select (hc v) (h.child w hw v) hw' (hi v).links (fun _ => links_skip)

def experiment (a : Allocation V) (G : Net V) (c : Cost V) (j : ℕ) :=
  a.draw G c j []

theorem Rules.regular (h : a.Rules G j) (hl : a.Live G j) (c : Cost V) :
    Regular G c (↑(j+1 : ℕ)) (a.experiment G c j) := by
  obtain ⟨hs,hp,he⟩ := h.valid hl c (w:=[]) (d:=j) (by simp)
  rw [h.top] at hs he
  rw [Nat.cast_succ]
  exact hs.regular hp (he one_pos) h.unit

end Allocation
end DirectedSteiner.Rounding
