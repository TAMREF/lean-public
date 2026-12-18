import DirectedSteiner.SAT.Substitution

/-! Index the degree-below-DU answers by their first DU evaluations.
A public list of 2DU distinct field elements works for every test. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


open Polynomial

abbrev Reply (K : Type) (D U : ℕ) := Fin (D*U) → K
abbrev Visit (D U : ℕ) := Fin (2*(D*U))

structure Nodes (K : Type) (D U : ℕ) where
  pos : 0 < D
  samples : 0 < U
  alpha : Visit D U ↪ K

namespace Nodes
variable {K : Type} {D U d : ℕ}

def build [Fintype K] (hd : 0 < D) (hu : 0 < U) (hw : 2*(D*U) ≤ Fintype.card K) :
    Nodes K D U where
  pos := hd
  samples := hu
  alpha := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hw))

variable (N : Nodes K D U)

include N in
theorem fits [Fintype K] : 2*(D*U) ≤ Fintype.card K := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding N.alpha

def seed : Fin U ↪ K :=
  (Fin.castLEEmb (show U ≤ 2*(D*U) from
    (Nat.le_mul_of_pos_left _ N.pos).trans (by omega))).trans N.alpha

def initial : Fin (D*U) ↪ K :=
  (Fin.castLEEmb (show D*U ≤ 2*(D*U) by omega)).trans N.alpha

variable [Field K]

def curve (c : Test K d U) (i : Fin d) : K[X] :=
  Lagrange.interpolate univ N.seed (fun j => c j i)

def loc (c : Test K d U) (a : K) : Point K d := fun i => (N.curve c i).eval a

theorem at_seed (c : Test K d U) (j : Fin U) : N.loc c (N.seed j) = c j :=
  funext fun _ => Lagrange.eval_interpolate_at_node _ N.seed.injective.injOn (mem_univ j)

theorem curve_degree (c : Test K d U) (i : Fin d) :
    (N.curve c i).natDegree ≤ U-1 := by
  apply natDegree_le_of_degree_le
  simpa only [curve,card_univ,Fintype.card_fin] using
    Lagrange.degree_interpolate_le (s:=univ) (v:=N.seed) (fun j => c j i) N.seed.injective.injOn

def reply (a : Reply K D U) :=
  Lagrange.interpolate univ N.initial a

theorem reply_degree (a : Reply K D U) : (N.reply a).degree < ↑(D*U) := by
  simpa only [reply,card_univ,Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s:=univ) (v:=N.initial) a N.initial.injective.injOn

def pack (p : K[X]) : Reply K D U := fun j => p.eval (N.initial j)

theorem packed (a : Reply K D U) : N.pack (N.reply a) = a :=
  funext fun j => Lagrange.eval_interpolate_at_node _ N.initial.injective.injOn (mem_univ j)

theorem unpack {p : K[X]} (hp : p.degree < ↑(D*U)) : N.reply (N.pack p) = p :=
  (Lagrange.eq_interpolate (s:=univ) (v:=N.initial) N.initial.injective.injOn
    (by simpa only [card_univ,Fintype.card_fin] using hp)).symm

def truth (c : Test K d U) (p : MvPolynomial (Fin d) K) :=
  N.pack (substCurve (N.curve c) p)

theorem restriction (c : Test K d U) {p : MvPolynomial (Fin d) K}
    (hp : p.totalDegree ≤ D-1) :
    N.reply (N.truth c p) = substCurve (N.curve c) p := by
  apply N.unpack
  have hd := N.pos
  have hu := N.samples
  have hlt : (D-1)*(U-1) < D*U :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) hu)
  apply lt_of_le_of_lt degree_le_natDegree
  exact WithBot.coe_lt_coe.mpr ((subst_degree _ (N.curve_degree c) p hp).trans_lt hlt)

theorem truthful (c : Test K d U) {p : MvPolynomial (Fin d) K}
    (hp : p.totalDegree ≤ D-1) (a : K) :
    (N.reply (N.truth c p)).eval a = MvPolynomial.eval (N.loc c a) p := by
  rw [N.restriction c hp,subst_eval]; rfl

def errors (a a' : Reply K D U) :=
  univ.filter fun j : Visit D U => (N.reply a).eval (N.alpha j) ≠ (N.reply a').eval (N.alpha j)

theorem distance {a a' : Reply K D U} (ha : a ≠ a') : D*U < (N.errors a a').card := by
  let S := univ.filter fun j : Visit D U =>
    (N.reply a).eval (N.alpha j) = (N.reply a').eval (N.alpha j)
  have hs : S.card < D*U := by
    by_contra! h
    have h' : (↑(D*U) : WithBot ℕ) ≤ ↑S.card := WithBot.coe_le_coe.mpr h
    have he : N.reply a = N.reply a' := eq_of_degrees_lt_of_eval_index_eq S
      N.alpha.injective.injOn ((N.reply_degree a).trans_le h') ((N.reply_degree a').trans_le h')
      (fun _ hj => (mem_filter.mp hj).2)
    exact ha (by rw [← N.packed a,he,N.packed])
  have hc : S.card + (N.errors a a').card = 2*(D*U) :=
    (card_filter_add_card_filter_not (s:=univ) _).trans (by rw [card_univ,Fintype.card_fin])
  omega

end Nodes
end DirectedSteiner.SAT
