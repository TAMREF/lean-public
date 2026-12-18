import DirectedSteiner.Tradeoff.Joint
import DirectedSteiner.Tradeoff.Fixed
import DirectedSteiner.Tradeoff.Rational

/-! Uniformity and the external size hypothesis. The predicate on programs
keeps the chosen machine or uniform circuit model explicit. In particular,
an arbitrary function on finite inputs is not declared uniform. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open Filter SAT

theorem Target.rational (P : Target) (h : Fraction P.γ) :
    Fraction P.p ∧ Fraction (P.p*P.γ) := by
  have ho : Fraction 1 := by simpa using Fraction.natural 1
  have ht : Fraction 2 := by simpa using Fraction.natural 2
  have hp := ho.div (ht.sub h (by linarith [P.gamma_lt])) (zero_lt_one.trans P.denom)
  exact ⟨hp,hp.mul h⟩

/-- The external hypothesis at constant one is sufficient because a
smaller saving absorbs any fixed constant. -/
structure SizeSH (Uniform : Program → Prop) (randomized : Bool) : Prop where
  excludes : ∀ R : Program, Uniform R → (randomized = false → Program.Deterministic R) →
    Program.Correct R → ∀ δ : ℝ, 0 < δ → δ < 1 →
    (∀ᶠ s : ℕ in atTop, ∀ F w, ((R s F).steps w:ℝ) ≤ two ((s:ℝ)^(1-δ))) → False

variable {Uniform : Program → Prop} {rand : Bool} {B : Bounds}

theorem SizeSH.saved (H : SizeSH Uniform rand) {R : Program} (hu : Uniform R)
    (hd : rand = false → Program.Deterministic R) (hc : Program.Correct R)
    {a : ℝ} (ht : Program.Within R a) (hp : 0 < a) (ha : a < 1) : False := by
  apply H.excludes R hu hd hc ((1-a)/2) (by linarith) (by linarith)
  rw [show 1 - (1-a)/2 = a + (1-a)/2 by ring]
  exact ht _ (by linarith)

theorem Saving.exclusion (P : Saving) (A : Algorithm B) (H : SizeSH Uniform rand)
    (hu : ∀ n, Uniform (Program.initial (P.solve A) n))
    (hd : rand = false → A.Deterministic) : ¬ B.Product P.θ P.ε := by
  intro hp
  obtain ⟨n,hc,ht,hf⟩ := Saving.joint A P hp
  rw [← P.formula] at ht
  exact H.saved (hu n) (hf ∘ hd) hc ht P.power_pos P.power_lt

theorem Target.exclusion (P : Target) (A : Algorithm B) (H : SizeSH Uniform rand)
    (hu : ∀ n, Uniform (Program.initial (P.solve A) n))
    (hd : rand = false → A.Deterministic) : ¬ B.Fixed P.γ P.η := by
  intro hp
  obtain ⟨n,hc,ht,hf⟩ := Target.fixedtarget A P hp
  have hx := zero_lt_one.trans P.denom
  exact H.saved (hu n) (hf ∘ hd) hc ht (div_pos (by linarith [P.time]) hx)
    ((div_lt_one hx).mpr (by linarith [P.budget]))

end DirectedSteiner.Tradeoff
