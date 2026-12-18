import DirectedSteiner.Encoding.Pairing

/-! Proposition A.3. A correct claim separates the two sides at every
address. A false claim identifies exactly those two sides. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


namespace Matching
variable {M : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (m : Matching M D) (x : Word M) (j : Fin M) (β : Bit)

theorem true_claim (h : x j = β) : Set.BijOn (m.query j β) (m.codes x) Set.univ := by
  have hi : Function.Injective ((m.query j β) ∘ (m.pair x j)) := by
    rintro ⟨z,a⟩ ⟨w,b⟩ he
    simp only [Function.comp_apply] at he
    have hw := congrArg Prod.fst he
    rw [m.first,m.first] at hw
    subst w
    have hn := mt (m.coincide x j β z).mp (not_not.mpr h)
    cases a <;> cases b
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl
  apply Copies.bijection (m.size x)
  rw [m.reindex x j,image_image,card_image_of_injective _ hi,card_univ,Fintype.card_prod,
    Fintype.card_bool,symbols]

theorem false_claim (h : x j ≠ β) :
    ((m.codes x).image (m.query j β)).card = Fintype.card (Address D) := by
  let f (z : Address D) := m.query j β (m.pair x j (z,false))
  have hi : Function.Injective f := by
    intro z w he
    have hp := congrArg Prod.fst he
    unfold f at hp
    rwa [m.first,m.first] at hp
  have he : (m.codes x).image (m.query j β) = univ.image f := by
    rw [m.reindex x j,image_image]
    ext y
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨z,a⟩,rfl⟩
      cases a
      · exact ⟨z,rfl⟩
      · exact ⟨z,(m.coincide x j β z).mpr h⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(z,false),rfl⟩
  rw [he,card_image_of_injective _ hi,card_univ]

theorem image :
    ((m.codes x).image (m.query j β)).card * 2^(if x j = β then 0 else 1 : ℕ) =
      Fintype.card (Symbol D) := by
  split
  · rename_i he
    rw [pow_zero,mul_one,card_image_of_injOn (m.true_claim x j β he).injOn,m.size]
  · rename_i he
    rw [pow_one,m.false_claim x j β he,symbols]

theorem project :
    (x j = β → Set.BijOn (m.query j β) (m.codes x) Set.univ) ∧
    (x j ≠ β → ((m.codes x).image (m.query j β)).card = Fintype.card (Symbol D) / 2) ∧
    Set.BijOn (unqueried (D:=D)) (m.codes x) Set.univ := by
  refine ⟨m.true_claim x j β,fun he => ?_,m.blank x⟩
  rw [m.false_claim x j β he,symbols,Nat.mul_div_cancel _ (by decide : 0 < 2)]

end Matching
end DirectedSteiner.Encoding
