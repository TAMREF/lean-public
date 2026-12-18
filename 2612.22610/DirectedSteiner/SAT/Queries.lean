import DirectedSteiner.SAT.Curve
import DirectedSteiner.Encodings

/-! Compare bit addresses using a separate coordinate on each visit,
including multiple visits to the same point. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


abbrev Index (K : Type) (d L : ℕ) := Point K d × Fin L
abbrev Query (D U L : ℕ) := Visit D U × Fin L
abbrev Rep (D U L : ℕ) := Query D U L × Fin (4*L)
abbrev Input (T : Type) (D U L : ℕ) := Rep D U L → Encoding.Code T
abbrev Output (T : Type) (D U L : ℕ) := Rep D U L → Encoding.Symbol T

variable {K : Type} [Field K] {d D U L : ℕ} (N : Nodes K D U)
    (E : K ≃ (Fin L → Bit))

def word (p : MvPolynomial (Fin d) K) (x : Index K d L) := E (MvPolynomial.eval x.1 p) x.2
def target (c : Test K d U) (j : Query D U L) : Index K d L := (N.loc c (N.alpha j.1),j.2)
def claim (a : Reply K D U) (j : Query D U L) := E ((N.reply a).eval (N.alpha j.1)) j.2

def miss (p : MvPolynomial (Fin d) K) (c : Test K d U) (a : Reply K D U)
    (j : Query D U L) : ℕ :=
  if word E p (target N c j) = claim N E a j then 0 else 1

theorem no_miss {p : MvPolynomial (Fin d) K} (hp : p.totalDegree ≤ D-1)
    (c : Test K d U) (j : Query D U L) : miss N E p c (N.truth c p) j = 0 := by
  rw [miss,claim,N.truthful c hp]
  exact ite_eq_left rfl

theorem many_misses {p : MvPolynomial (Fin d) K} (hp : p.totalDegree ≤ D-1)
    (c : Test K d U) {a : Reply K D U} (ha : a ≠ N.truth c p) :
    D*U < ∑ j, miss N E p c a j := by
  rw [Fintype.sum_prod_type]
  apply (N.distance ha).trans_le
  calc
    _ = ∑ _ ∈ N.errors a (N.truth c p), (1:ℕ) := by simp
    _ ≤ ∑ j ∈ N.errors a (N.truth c p), ∑ k, miss N E p c a (j,k) := by
      apply sum_le_sum
      intro j hj
      have he := (mem_filter.mp hj).2
      rw [N.truthful c hp] at he
      have hd : ¬ ∀ k : Fin L, word E p (target N c (j,k)) = claim N E a (j,k) :=
        fun h => he (E.injective (funext h).symm)
      obtain ⟨k,hk⟩ := not_forall.mp hd
      exact (show 1 ≤ miss N E p c a (j,k) by rw [miss,ite_eq_right hk]).trans
        (single_le_sum (f:=fun k => miss N E p c a (j,k)) (fun _ _ => Nat.zero_le _) (mem_univ k))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

variable [Fintype K] {T : Type} [Fintype T] [DecidableEq T]
    (m : Encoding.Matching (Fintype.card (Index K d L)) T)

def allowed (D U : ℕ) (p : MvPolynomial (Fin d) K) : Finset (Input T D U L) :=
  Copies.repeatCode (4*L) (fun _ : Query D U L => m.entries (word E p))

def read (c : Test K d U) (a : Reply K D U) : Input T D U L → Output T D U L :=
  Copies.repeatMap (4*L) (fun j : Query D U L => m.bitTest (target N c j) (claim N E a j))

theorem allowed_size (p : MvPolynomial (Fin d) K) :
    (allowed E m D U p).card = Fintype.card (Output T D U L) :=
  Copies.size _ _ (fun _ => m.entry_size _)

theorem image_count (p : MvPolynomial (Fin d) K) (c : Test K d U) (a : Reply K D U) :
    ((allowed E m D U p).image (read N E m c a)).card * 2^(4*L * ∑ j, miss N E p c a j) =
      Fintype.card (Output T D U L) :=
  Copies.repeat_image _ _ _ _ (fun j => m.bit_image (word E p) (target N c j) (claim N E a j))

theorem true_map {p : MvPolynomial (Fin d) K} (hp : p.totalDegree ≤ D-1)
    (c : Test K d U) :
    Set.BijOn (read N E m c (N.truth c p)) (allowed E m D U p) Set.univ := by
  apply Copies.bijection (allowed_size E m p)
  simpa only [no_miss N E hp,sum_const_zero,mul_zero,pow_zero,mul_one] using
    image_count N E m p c (N.truth c p)

theorem false_map {p : MvPolynomial (Fin d) K} (hp : p.totalDegree ≤ D-1)
    (c : Test K d U) {a : Reply K D U} (ha : a ≠ N.truth c p) :
    ((allowed E m D U p).image (read N E m c a)).card * (2^L)^(4*(D*U)) ≤
      Fintype.card (Output T D U L) := by
  rw [← image_count N E m p c a,← pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc,mul_comm L]
  exact Nat.mul_le_mul_left _ (many_misses N E hp c ha).le

end DirectedSteiner.SAT
