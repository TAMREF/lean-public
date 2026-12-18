import DirectedSteiner.Decoding.Vectors
import DirectedSteiner.Lower.Consistency

/-! A repeated consistency protocol on the original block choices, with all
local tests, the flag estimate and the size bounds discharged. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open SAT Models VectorTest

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {I : Type} [Fintype I] {p d s L a U : ℕ} (S : Blocks I p d)

private theorem repeated_vertices (D : Design s U) (hp : 0 < p) (hs : p ≤ s)
    (hv : ∀ i, (S.vars i).card ≤ a) (ha : 1 ≤ a) (hl : 2 * volume s p U ≤ L) :
    Fintype.card (Protocol.Node (S.Tuple (2^L)) D.Z D.W D.C) ≤ (2^L)^(a*5) := by
  have sp := hp.trans_le hs
  have hN : 2^L ≤ (2^L)^a := Nat.le_self_pow (by omega) _
  have hk : Fintype.card (D.Sinks p) ≤ (2^L)^a :=
    (D.sinks sp hp).trans ((Nat.pow_le_pow_right (by decide) hl).trans hN)
  have hZ : (Fintype.card D.Z)^p ≤ (2^L)^a :=
    (D.states sp).trans ((Nat.pow_le_pow_right (by decide) (by omega : volume s p U ≤ L)).trans hN)
  have hx (i : Fin p) : Fintype.card (S.Tuple (2^L) i) ≤ (2^L)^a := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by positivity) (hv i)
  have hlow := D.lower.trans ((D.tests_le sp).trans hk)
  have hz := (D.alphabet_pos sp).trans_le D.output
  rw [pow_mul]
  exact (Protocol.vertices_bound (W:=D.W) (C:=D.C) hx hz).trans
    (vertex_count (by omega) (by omega) hZ le_rfl hk)

theorem repeated (D : Design s U) (hp : 0 < p) (hs : p ≤ s)
    (hc : p * Fintype.card I * L ≤ s)
    (hv : ∀ i, (S.vars i).card ≤ a) (ha : 1 ≤ a)
    (hl : 2 * volume s p U ≤ L) :
    ∃ P : Protocol (S.Tuple (2^L)) D.Z D.W D.C (D.A p),
      P.Laws (1/2^U) (1/2^U) ∧ Truthful P ∧
      (∀ x, P.witness (S.history x)) ∧
      (∀ v, P.witness v → ∃ x, v = S.history x) ∧
      ((2:ℝ)^U ≤ Fintype.card (D.Sinks p)) ∧
      Fintype.card (Protocol.Node (S.Tuple (2^L)) D.Z D.W D.C) ≤ (2^L)^(a*5) ∧
      ∀ m : ℝ, (∀ x, m ≤ S.count x) →
        ∀ y : Table I (2^L), Few P (S.negative y) (2^U) m := by
  obtain ⟨X,hX⟩ := S.consistency hp hc
  let P := game D X
  have sp := hp.trans_le hs
  have hw (v : History (S.Tuple (2^L))) :
      P.witness v ↔ ∃ x, v = S.history x := (VectorTest.identity D X v).trans (hX v)
  have H : P.Laws (1/2^U) (1/2^U) := by
    have H₀ := VectorTest.laws D X hp sp
    have hh := D.N.half
    rw [D.field] at hh
    have hq : 0 < order s := by unfold order; positivity
    have hu : honestRate (degree s) (order s) U ≤ 1 / (2:ℝ)^U := by
      have he := (cost_rate (U:=U) (degree_pos s) hq hh).2.2
      rw [div_eq_mul_one_div (2:ℝ)] at he
      exact le_of_mul_le_mul_left he (by norm_num)
    have hf := (rate_compare (degree_pos s) hq).trans hu
    refine ⟨H₀.stages,H₀.branching,by positivity,by positivity,H₀.size,H₀.truthful,
      H₀.local_flag,?_,?_⟩
    · exact fun v h => (H₀.unflagged v h).trans (mul_le_mul_of_nonneg_left hu (by positivity))
    · exact fun v c i => (H₀.flagged v c i).trans (mul_le_mul_of_nonneg_right hf (by positivity))
  refine ⟨P,H,?_,fun x => (hw _).mpr ⟨x,rfl⟩,fun v => (hw v).mp,?_,
    repeated_vertices S D hp hs hv ha hl,?_⟩
  · intro c v w b a hb ha i he
    have answer (t : History (S.Tuple (2^L))) (z : D.A p) (hz : z ∈ P.clear t c) :
        z i = (family D X).honest D.N t c i :=
      not_not.mp (no_flag.mp (mem_filter.mp hz).2 i)
    apply congrArg (SAT.read D.N D.E D.m c)
    rw [answer v b hb,answer w a ha,Family.honest,Family.honest,he]
  · have hq : 2 ≤ order s := (show 2 ≤ 4*s by omega).trans (order_lower s)
    have ht : 2^U ≤ Fintype.card D.C := by
      rw [D.tests_size]
      exact (Nat.pow_le_pow_left hq U).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_mul_of_pos_left _ (vars_pos _)))
    exact_mod_cast ht.trans (D.tests_le (h:=p) sp)
  · intro m hm y v hv
    apply H.unflagged
    intro hwv
    obtain ⟨x,rfl⟩ := (hw v).mp hwv
    rw [S.selected_count] at hv
    exact hv.not_ge (hm _)

end DirectedSteiner.Lower.Blocks
