import DirectedSteiner.Tradeoff.Tapes
import DirectedSteiner.Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exponent bound is eventual for every positive extra exponent,
uniformly in formulas and tapes. A fixed initial segment uses enumeration. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open Filter SAT

abbrev Program := ∀ s : ℕ, Formula s → Decision

namespace Program
variable (R : Program)

def Correct := ∀ s F, (R s F).Correct F
def Deterministic := ∀ s F, (R s F).Deterministic

def Within (a : ℝ) := ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℕ in atTop,
  ∀ F w, ((R s F).steps w:ℝ) ≤ two ((s:ℝ)^(a+δ))

def initial (n : ℕ) : Program :=
  fun s F => if s < n then Decision.enumerate F else R s F

theorem pad {a : ℝ} {d : Prop}
    (hc : ∀ᶠ s in atTop, ∀ F, (R s F).Correct F)
    (ht : Within R a) (hd : d → Deterministic R) :
    ∃ n, Correct (initial R n) ∧ Within (initial R n) a ∧
      (d → Deterministic (initial R n)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hc
  refine ⟨n,?_,?_,?_⟩
  · intro s F
    unfold initial
    split
    · exact Decision.enumeration F
    · rename_i hs; exact hn s (by omega) F
  · intro δ hδ
    filter_upwards [ht δ hδ,eventually_ge_atTop n] with s hs hn
    intro F
    rw [initial,ite_eq_right hn.not_gt]
    exact hs F
  · intro h s F
    unfold initial
    split
    · exact inferInstanceAs (Subsingleton Unit)
    · exact hd h s F

theorem power_bound {n : ℕ} {z : ℝ} (h : lg n ≤ z) : (n:ℝ) ≤ two z := by
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero]; exact two_nonneg _
  exact (le_two (by positivity)).mpr h

end Program
end DirectedSteiner.Tradeoff
