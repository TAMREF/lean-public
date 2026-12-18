import DirectedSteiner.SAT.Formula
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! The product bound for ordered lists of independent uniform points. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


open MvPolynomial

abbrev Point (K : Type) (d : ℕ) := Fin d → K
abbrev Test (K : Type) (d U : ℕ) := Fin U → Point K d

variable {K : Type} [Fintype K] {d U D : ℕ}

theorem points : Fintype.card (Point K d) = Fintype.card K ^ d := by
  rw [Fintype.card_fun,Fintype.card_fin]

theorem tests : Fintype.card (Test K d U) = Fintype.card K ^ (d*U) := by
  rw [Fintype.card_fun,points,Fintype.card_fin,pow_mul]

variable [Field K]

def zeros (p : MvPolynomial (Fin d) K) := univ.filter (fun x : Point K d => eval x p = 0)

theorem sz {p : MvPolynomial (Fin d) K} (hp : p ≠ 0) (hd : p.totalDegree ≤ D) :
    ((zeros p).card:ℝ) ≤ (Fintype.card (Point K d):ℝ) * (D / (Fintype.card K:ℝ)) := by
  have hs := schwartz_zippel_totalDegree hp univ
  rw [Fintype.piFinset_univ,card_univ,div_le_div_iff₀ (by positivity) (by positivity)] at hs
  have hn : (zeros p).card * Fintype.card K ≤ p.totalDegree * Fintype.card K ^ d := by
    unfold zeros
    exact_mod_cast hs
  rw [points,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (D:ℝ)]
  exact_mod_cast hn.trans (Nat.mul_le_mul_right _ hd)

def vanish (p : MvPolynomial (Fin d) K) (U : ℕ) :=
  univ.filter (fun c : Test K d U => ∀ j, eval (c j) p = 0)

theorem independent (p : MvPolynomial (Fin d) K) :
    (vanish p U).card = (zeros p).card ^ U := by
  have he : vanish p U = Fintype.piFinset (fun _ : Fin U => zeros p) := by
    ext x
    simp [vanish,Fintype.mem_piFinset,zeros]
  rw [he,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]

theorem sampled {p : MvPolynomial (Fin d) K} (hp : p ≠ 0) (hd : p.totalDegree ≤ D) :
    ((vanish p U).card:ℝ) ≤ (Fintype.card (Test K d U):ℝ) * (D / (Fintype.card K:ℝ))^U := by
  rw [independent,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (sz hp hd) _

end DirectedSteiner.SAT
