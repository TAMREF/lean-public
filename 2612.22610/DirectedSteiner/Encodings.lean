import DirectedSteiner.Encoding.Table

/-! Lemma 10.2. Use the concrete matching vectors of Lemma A.1.
The table and bit addresses may be relabeled by Matching.table. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


variable {M : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def Short (m : Matching M D) :=
  2 ≤ Fintype.card (Symbol D) ∧
  (length D:ℝ) ≤ two (79*rate M) ∧
  ∀ x : Word M, (m.codes x).card = Fintype.card (Symbol D) ∧
    Set.BijOn (unqueried (D:=D)) (m.codes x) Set.univ ∧
    ∀ j β, (x j = β → Set.BijOn (m.query j β) (m.codes x) Set.univ) ∧
      (x j ≠ β → ((m.codes x).image (m.query j β)).card = Fintype.card (Symbol D)/2)

theorem short_of_length (m : Matching M D) (hl : (length D:ℝ) ≤ two (79*rate M)) :
    Short m := by
  refine ⟨branching D,hl,fun x => ⟨m.size x,m.blank x,fun j β => ?_⟩⟩
  obtain ⟨ht,hf,_⟩ := m.project x j β
  exact ⟨ht,hf⟩

theorem record (hM : 4 ≤ M) : Short (matching M) :=
  short_of_length (matching M) (length_bound hM)

end DirectedSteiner.Encoding
