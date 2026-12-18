import DirectedSteiner.Fixed.Collision
import DirectedSteiner.Fixed.Reader

/-! Each pair of a position and a bit requests a separate table. A changed
field value forces a bit error even when the representation is not onto. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

abbrev Index (K : Type) (d L : ℕ) := SAT.Point K d × Fin L
abbrev Request (m L : ℕ) := Fin m × Fin L
abbrev CopiesAt (m L : ℕ) := Request m L × Fin (8*L)
abbrev Bundle (m L : ℕ) (Z : Type) := CopiesAt m L → Z

variable {K Z W : Type} [Field K] {d b w m L : ℕ}

namespace Code

variable (A : Code K (d*b) w m)
    (E : K ↪ Vec Bit L) [Fintype W] [DecidableEq W] (R : Reader (Index K d L) Z W)

def word (x : Symbol K d b w) (j : Request m L) (i : Index K d L) : Bit :=
  E (MvPolynomial.eval i.1 (A.poly x j.1)) i.2

def target (c : Query K d w) (j : Request m L) : Index K d L := (A.point c j.1,j.2)
def claim (a : Vec K m) (j : Request m L) := E (a j.1) j.2

theorem many_misses (x : Symbol K d b w) (c : Query K d w) {a : Vec K m}
    (ha : a ∈ A.family (d*b+1)) (he : a ≠ A.answer c x) :
    3*m ≤ 4*∑ j, Reader.miss (A.word E x) (A.target c) (claim E a) j := by
  rw [Fintype.sum_prod_type]
  apply (A.distance ha (A.truthful x c) he).trans
  apply Nat.mul_le_mul_left
  let F := univ.filter (fun j => a j ≠ A.answer c x j)
  calc
    _ = ∑ _ ∈ F, (1:ℕ) := by simp [F]
    _ ≤ ∑ j ∈ F, ∑ t, Reader.miss (A.word E x) (A.target c) (claim E a) (j,t) := by
      apply sum_le_sum
      intro j hj
      have h : ¬ ∀ t, A.word E x (j,t) (A.target c (j,t)) = claim E a (j,t) :=
        fun h => (mem_filter.mp hj).2 (E.injective (funext h).symm)
      obtain ⟨t,ht⟩ := not_forall.mp h
      exact (show 1 ≤ Reader.miss (A.word E x) (A.target c) (claim E a) (j,t) by
        rw [Reader.miss,ite_eq_right ht]).trans (single_le_sum
          (f:=fun t => Reader.miss (A.word E x) (A.target c) (claim E a) (j,t))
            (fun _ _ => Nat.zero_le _) (mem_univ t))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def codes (x : Symbol K d b w) := R.allowed (8*L) (A.word E x)
def read (c : Query K d w) (a : Vec K m) := R.query (8*L) (A.target c) (claim E a)

theorem truth (x : Symbol K d b w) (c : Query K d w) :
    Set.BijOn (A.read E R c (A.answer c x)) (A.codes E R x) Set.univ :=
  R.full _ _ _ _ (fun _ => rfl)

theorem false_word (x : Symbol K d b w) (c : Query K d w) {a : Vec K m}
    (ha : a ∈ A.family (d*b+1)) (he : a ≠ A.answer c x) :
    ((A.codes E R x).image (A.read E R c a)).card * 2^(6*(L*m)) ≤
      Fintype.card (Bundle m L W) := by
  refine le_trans ?_ (R.limited (8*L) (A.word E x) (A.target c) (claim E a))
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have hh := Nat.mul_le_mul_left (2*L) (A.many_misses E x c ha he)
  simpa only [← mul_assoc,show 2*L*3 = 6*L by ring,show 2*L*4 = 8*L by ring] using hh

include R in
omit [Field K] in
theorem outputs (hl : 0 < L) : 2^m ≤ Fintype.card (Bundle m L W) := by
  simp only [Bundle,CopiesAt,Request,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.pow_le_pow_left R.branching _).trans (Nat.pow_le_pow_right
    (lt_of_lt_of_le (by decide) R.branching) ((Nat.le_mul_of_pos_right _ hl).trans
      (Nat.le_mul_of_pos_right _ (by positivity))))

omit [Field K] in
theorem encodable [Fintype K] (E : K ↪ Vec Bit L) : Fintype.card K ≤ 2^L := by
  have h := Fintype.card_le_of_injective E E.injective
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  exact h

end Code
end DirectedSteiner.Fixed
