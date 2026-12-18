import DirectedSteiner.Encoding.Length

/-! A table lists bits by a finite address set. All instantiations below
use an explicit matching family. Its dimensions can be kept abstract
while the test and the bounds on its image are composed. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


variable {J D : Type} [Fintype J] [Fintype D] [DecidableEq D]

def reindexWord (x : J → Bit) : Word (Fintype.card J) :=
  fun i => x ((Fintype.equivFin J).symm i)

namespace Matching
variable (m : Matching (Fintype.card J) D)

def entries (x : J → Bit) := m.codes (reindexWord x)

def bitTest (j : J) (β : Bit) := m.query (Fintype.equivFin J j) β

theorem entry_size (x : J → Bit) : (m.entries x).card = Fintype.card (Symbol D) :=
  m.size _

theorem bit_image (x : J → Bit) (j : J) (β : Bit) :
    ((m.entries x).image (m.bitTest j β)).card * 2^(if x j = β then 0 else 1 : ℕ) =
      Fintype.card (Symbol D) := by
  have hp := m.image (reindexWord x) (Fintype.equivFin J j) β
  rw [show reindexWord x (Fintype.equivFin J j) = x j by simp [reindexWord]] at hp
  exact hp

theorem table (x : J → Bit) :
    (m.entries x).card = Fintype.card (Symbol D) ∧
    Set.BijOn (unqueried (D:=D)) (m.entries x) Set.univ ∧
    ∀ j β, (x j = β → Set.BijOn (m.bitTest j β) (m.entries x) Set.univ) ∧
      (x j ≠ β → ((m.entries x).image (m.bitTest j β)).card = Fintype.card (Symbol D)/2) := by
  refine ⟨m.entry_size x,m.blank _,?_⟩
  intro j β
  have h := m.project (reindexWord x) (Fintype.equivFin J j) β
  rw [show reindexWord x (Fintype.equivFin J j) = x j by simp [reindexWord]] at h
  exact ⟨h.1,h.2.1⟩

end Matching
end DirectedSteiner.Encoding
