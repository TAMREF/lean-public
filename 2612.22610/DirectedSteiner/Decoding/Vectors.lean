import DirectedSteiner.Tradeoff.Attempt

/-! A direct curve test for binary vector sums. Each coordinate has a
distinct monomial. The bounds include the graph and its scan cost. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.VectorTest
open SAT Tradeoff

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {s h U : ℕ} {V : Fin h → Type} [∀ i, Fintype (V i)]
    (D : Design s U) (X : ∀ i, V i → Fin s → ZMod 2)

def label (s : ℕ) : Fin s ↪ (Fin (vars s) → Fin (radix s)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (show s ≤ 4*s by omega).trans (space s)))

def power (j : Fin s) : Fin (vars s) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => (label s j k).val

def poly (x : Fin s → ZMod 2) : MvPolynomial (Fin (vars s)) D.K :=
  ∑ j, MvPolynomial.monomial (power j) (Book.liftBit D.K (x j))

private theorem power_injective : Function.Injective (power (s:=s)) := by
  intro i j hij
  apply (label s).injective
  exact funext fun k => Fin.ext (congrArg (fun p : Fin (vars s) →₀ ℕ => p k) hij)

private theorem poly_sum (x : Fin h → Fin s → ZMod 2) :
    (∑ i, poly D (x i)) = poly D (∑ i, x i) := by
  unfold poly
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← map_sum,← map_sum,Finset.sum_apply]

private theorem poly_zero (x : Fin s → ZMod 2) : poly D x = 0 ↔ x = 0 := by
  constructor
  · intro hp
    funext j
    have he : (poly D x).coeff (power j) = Book.liftBit D.K (x j) := by
      rw [poly,MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial,power_injective.eq_iff,sum_ite_eq,mem_univ,ite_true]
    apply (ZMod.castHom_injective (n:=2) (R:=D.K))
    change Book.liftBit D.K (x j) = Book.liftBit D.K 0
    rw [← he,hp,AddMonoidAlgebra.coeff_zero,zero_apply,map_zero]
  · rintro rfl
    simp [poly]

theorem degree_bound (x : Fin s → ZMod 2) :
    (poly D x).totalDegree ≤ degree s - 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hv := vars_pos s
  calc
    _ ≤ ∑ _ : Fin (vars s), (radix s - 1) :=
      sum_le_sum fun i _ => Nat.le_sub_one_of_lt (label s j i).isLt
    _ = vars s * (radix s - 1) := by simp
    _ ≤ _ := by rw [degree,Nat.mul_sub,mul_one]; omega

def family : Family V D.K (vars s) (degree s) where
  localPoly i x := poly D (X i x)
  bound i x := degree_bound D (X i x)

def game : Protocol V D.Z D.W D.C (D.A h) :=
  (family D X).game D.N D.E D.m

def work := scan (tableSize s) (Fintype.card D.T) h (2^(3*blocks s h))
  (Fintype.card D.C) (Fintype.card (D.A h)) (Fintype.card (Protocol.Node V D.Z D.W D.C))
  (Fintype.card (game D X).UnitNode)

theorem identity (v : History V) :
    (game D X).witness v ↔ (∑ i, X i (v i)) = 0 := by
  have _ : Fintype (History V) := inferInstance
  change (∑ i, poly D (X i (v i))) = 0 ↔ _
  rw [poly_sum,poly_zero]

theorem laws (hh : 0 < h) (hs : 0 < s) :
    (game D X).Laws (honestRate (degree s) (order s) U)
      (falseRate (degree s) (order s) U) := by
  have _ : Fintype (History V) := inferInstance
  rw [← D.field]
  exact (family D X).laws D.N D.E D.m hh (by have := bits_lower hs; omega)

theorem bounds (hh : 0 < h) (hs : h ≤ s)
    (hv : ∀ i, Fintype.card (V i) ≤ 2^(3*blocks s h)) :
    let P := game D X
    let n := Fintype.card P.UnitNode
    let k := Fintype.card (D.Sinks h)
    4*s ≤ n ∧ 0 < k ∧ k ≤ n ∧ 0 < work D X ∧
      lg k ≤ h*U*(overhead s:ℝ) ∧
      max (lg n) (lg (work D X)) ≤ 1206*((s:ℝ)/h) + h*U*(overhead s:ℝ) := by
  intro P n k
  have sp := hh.trans_le hs
  have he := D.lower_extent sp hh
  have hz := (D.alphabet_pos sp).trans_le D.output
  have hk := D.tests_pos.trans_le (D.tests_le (h:=h) sp)
  have ht : k ≤ Fintype.card (Protocol.Node V D.Z D.W D.C) :=
    Fintype.card_le_of_injective _ P.graph.term.injective
  have hvn : Fintype.card (Protocol.Node V D.Z D.W D.C) ≤ n := by
    let f : Protocol.Node V D.Z D.W D.C → P.UnitNode := fun x => Ports.stop P.graph x 0
    exact Fintype.card_le_of_injective f (fun _ _ eq => (Prod.mk.inj (Sum.inl.inj eq)).1)
  have hv₀ := D.lower.trans ((D.tests_le sp).trans ht)
  have hn₀ := hv₀.trans hvn
  have hn : 0 < n := by omega
  have hwork : 0 < work D X := by
    have hn' : 0 < Fintype.card (game D X).UnitNode := hn
    unfold work scan
    positivity
  have hvertices : Fintype.card (Protocol.Node V D.Z D.W D.C) ≤ extent s h U ^ 5 := by
    apply (Protocol.vertices_bound (W:=D.W) (C:=D.C) hv hz).trans
    exact vertex_count (by omega) (by omega) (D.bounded_states sp) (raw_choices ..)
      (D.bounded_sinks sp hh)
  have hunit : n ≤ extent s h U ^ 50 := by
    apply (Protocol.bounded (laws D X hh sp)).2.1.trans
    apply (Clique.port_size (show 3 ≤ Fintype.card (Protocol.Node V D.Z D.W D.C)
      by omega)).trans
    exact (Nat.pow_le_pow_left hvertices 10).trans_eq (pow_mul _ 5 10).symm
  have hscan : work D X ≤ extent s h U ^ 201 := by
    have hc := (D.tests_le sp).trans (D.bounded_sinks sp hh)
    have ha := D.responses_le.trans (D.bounded_sinks sp hh)
    apply scan_le (by omega) (D.table_bound.trans (Nat.pow_le_pow_left hc 2)) _
      (by omega) (raw_choices ..) hc ha hvertices hunit
    rw [D.dim]
    exact Encoding.enumerable (table_large sp)
  refine ⟨hn₀,hk,ht.trans hvn,hwork,?_,max_le ?_ (log_work hwork hh hs hscan)⟩
  · apply (log_nat hk (D.sinks sp hh)).trans
    exact_mod_cast (Nat.mul_le_mul_right (volume s h U) (show 2 ≤ 402 by decide)).trans
      (pay_volume sp)
  · exact log_work hn hh hs (U:=U) (hunit.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end DirectedSteiner.VectorTest
