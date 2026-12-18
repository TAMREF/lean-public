import DirectedSteiner.Tradeoff.TermBound

/-! Section 11. Envelope bounds suffice without computing them. The
deterministic and finite-tape implications hold for the same program.
The conditional exclusions explicitly take the size hypothesis and
membership in the chosen uniform computational model. -/

noncomputable section
namespace DirectedSteiner.Tradeoff

export Saving (joint)
export Target (fixedtarget)

theorem ktermtime {c η γ : ℝ} (hc : 0 < c) (he : 0 ≤ η) (hg : 0 ≤ γ) (hs : η+γ < 1)
    {B : Bounds} (A : Algorithm B) {Uniform : Program → Prop} {rand : Bool}
    (H : SizeSH Uniform rand) (hd : rand = false → A.Deterministic)
    (hu : ∀ P : Saving, Fraction P.θ → Fraction P.ε →
      ∀ n, Uniform (Program.initial (P.solve A) n)) : ¬ B.ByTerminals c η γ := by
  obtain ⟨P,ht,hp,hu',hs'⟩ := saving hc he hg hs
  exact fun hb => P.exclusion A H (hu P ht hp) hd (P.by_terminals hc he hg hu' hs' hb)

end DirectedSteiner.Tradeoff
