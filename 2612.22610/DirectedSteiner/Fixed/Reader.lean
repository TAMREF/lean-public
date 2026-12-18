import DirectedSteiner.Encodings
import DirectedSteiner.Clique.Copies

/-! The three encoding constructions share these finite guarantees.
An upper bound on the image suffices for the two-copy odd-field scheme. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

abbrev Bit := Clique.Bit

structure Reader (J Z W : Type) [Fintype W] [DecidableEq W] where
  entries : (J → Bit) → Finset Z
  blank : Z → W
  ask : J → Bit → Z → W
  branching : 2 ≤ Fintype.card W
  size : ∀ x, (entries x).card = Fintype.card W
  unused : ∀ x, Set.BijOn blank (entries x) Set.univ
  truth : ∀ x j, Set.BijOn (ask j (x j)) (entries x) Set.univ
  falsehood : ∀ x j β, x j ≠ β → ((entries x).image (ask j β)).card * 2 ≤ Fintype.card W

def standard (J : Type) [Fintype J] {D : Type} [Fintype D] [DecidableEq D]
    (m : Encoding.Matching (Fintype.card J) D) :
    Reader J (Encoding.Code D) (Encoding.Symbol D) where
  entries := m.entries
  blank := Encoding.unqueried
  ask := m.bitTest
  branching := Encoding.branching D
  size := m.entry_size
  unused x := (m.table x).2.1
  truth x j := ((m.table x).2.2 j _).1 rfl
  falsehood x j β h := by
    have he := m.bit_image x j β
    rw [ite_eq_right h,pow_one] at he
    exact he.le

namespace Reader

variable {J Z W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (R : Reader J Z W) (r : ℕ) (x : I → J → Bit) (j : I → J) (β : I → Bit)

def allowed := Copies.repeatCode r fun i => R.entries (x i)
def query := Copies.repeatMap r fun i => R.ask (j i) (β i)

def miss (i : I) : ℕ := if x i (j i) = β i then 0 else 1

theorem cardinal : (R.allowed r x).card = Fintype.card (I × Fin r → W) :=
  Copies.size _ _ (fun _ => R.size _)

theorem full (h : ∀ i, x i (j i) = β i) :
    Set.BijOn (R.query r j β) (R.allowed r x) Set.univ := by
  apply Copies.bijection (R.cardinal r x)
  unfold allowed query Copies.repeatCode Copies.repeatMap
  rw [Copies.image_all]
  have ht (i : I) : (R.entries (x i)).image (R.ask (j i) (β i)) = univ := by
    rw [← h i]
    exact eq_univ_of_card _ ((card_image_of_injOn (R.truth (x i) (j i)).injOn).trans (R.size _))
  simp only [ht,Fintype.piFinset_univ,card_univ]

theorem limited :
    ((R.allowed r x).image (R.query r j β)).card * 2^(r * ∑ i, miss x j β i) ≤
      Fintype.card (I × Fin r → W) := by
  have he : r * ∑ i, miss x j β i = ∑ p : I × Fin r, miss x j β p.1 := by
    rw [Fintype.sum_prod_type,mul_sum]
    simp
  unfold allowed query Copies.repeatCode Copies.repeatMap
  rw [he,Copies.image_all,Fintype.card_piFinset,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply (prod_le_prod (s:=univ) (g:=fun _ => Fintype.card W) ?_).trans_eq
  · rw [prod_const,card_univ,Fintype.card_fun]
  · intro p _
    dsimp only [miss]
    split
    · rw [pow_zero,mul_one]
      exact card_image_le.trans_eq (R.size _)
    · rename_i h
      rw [pow_one]
      exact R.falsehood _ _ _ h

end Reader
end DirectedSteiner.Fixed
