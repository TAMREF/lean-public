import DirectedSteiner.Fixed.Degrees
import Mathlib.Algebra.CharP.CharAndCard

/-! The prime-field maps used by both transfers exist over every field
supporting the indicated tower. Only its cardinality is needed here. -/

noncomputable section
namespace DirectedSteiner.Fixed.Transfer

variable {K : Type} [Field K] [Fintype K] {q s : ℕ}

theorem integer_embedding (hq : q.Prime) (T : Tower K q) :
    ∃ f : ZMod q →+* K, Function.Injective f := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP K q := charP_of_card_eq_prime_pow T.order
  exact ⟨ZMod.castHom (dvd_refl q) K,ZMod.castHom_injective K⟩

theorem syndrome_embedding (T : Tower K (2^s)) :
    ∃ f : ZMod 2 →+* K, Function.Injective f := by
  have hcard : Fintype.card K = 2^(s*2) := by rw [T.order,← pow_mul]
  have : CharP K 2 := charP_of_card_eq_prime_pow hcard
  exact ⟨ZMod.castHom (dvd_refl 2) K,ZMod.castHom_injective K⟩

end DirectedSteiner.Fixed.Transfer
