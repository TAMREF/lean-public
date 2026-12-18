import DirectedSteiner.Models.Sparse

/-! A complete regular system on 3q variables with 6q blocks.
For fixed positive b, both the moment order and the degree grow linearly. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity.Sparse
open DirectedSteiner.Lower

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem reindex {I R R' : Type} [Fintype I] {A : R → Bits I} {k d : ℕ}
    (H : Spread A k d) (e : R' ≃ R) : Spread (fun i => A (e i)) k d := by
  constructor
  · intro T hT he
    apply (map_eq_empty (f := e.toEmbedding)).mp
    apply H.distinct _ (by rw [card_map]; exact hT)
    rw [sum_map]
    exact he
  · intro T hlo hhi
    have h := H.large (T.map e.toEmbedding) (by rw [card_map]; exact hlo)
      (by rw [card_map]; exact hhi)
    rw [sum_map] at h
    exact h

theorem regular_system {q b a : ℕ} (hb : 0 < b) (hq : scale b * (16*b) ≤ q)
    (ha : a ≤ 6*q) (hs : 9*q < a*b) :
    let k := q / scale b
    let d := 4*(k/8)
    6*b ≤ d ∧ d ≤ 3*q ∧ q ≤ 4 * scale b * d ∧
    ∃ (A : Fin (6*q) × Fin b → Bits (Var q))
      (r : Fin (6*q) × Fin b → ZMod 2) (S : Blocks (Var q) (6*q) d),
      (∀ v, (univ.filter fun i => A i v ≠ 0).card = 6*b) ∧
      (∀ i c, ∃! j, A i (c,j) ≠ 0) ∧
      (∀ i, (S.vars i).card ≤ 3*b) ∧
      Spread A k d ∧ S.D = density (coeff A r k) ∧
      (∀ i x, S.bad i x ↔ ∃ j, (∑ l, A (i,j) l * x l) ≠ r (i,j)) ∧
      (∀ x, 6*q < S.count x + a) ∧
      ∀ T : Finset (Fin (6*q) × Fin b), T.card ≤ k →
        (∑ x, S.D x * chi (∑ i ∈ T, A i) x) =
          sign (∑ i ∈ T, r i) * (Fintype.card (Bits (Var q)) : ℝ) := by
  intro k d
  have hscale : 0 < scale b := by unfold scale; positivity
  have hqpos : 0 < q := lt_of_lt_of_le (Nat.mul_pos hscale (by omega)) hq
  have hk : 16*b ≤ k := (Nat.le_div_iff_mul_le hscale).2 (by rw [Nat.mul_comm]; exact hq)
  have hkq : k ≤ q := Nat.div_le_self _ _
  have hd : 6*b ≤ d := by unfold d; omega
  have hdq : d ≤ 3*q := by unfold d; omega
  have hqd : q ≤ 4 * scale b * d := by
    calc
      q ≤ scale b * (k+1) := (Nat.lt_mul_div_succ q hscale).le
      _ ≤ scale b * (4*d) := Nat.mul_le_mul_left _ (by unfold d; omega)
      _ = 4 * scale b * d := by ring
  obtain ⟨π,hreg,hrow,H⟩ := sparse hb hqpos
  let e : (Fin (6*q) × Fin b) ≃ Row q b := Fintype.equivOfCardEq (by
    simp only [Row,Fintype.card_prod,Fintype.card_fin]
    ring)
  let A (i : Fin (6*q) × Fin b) := rows π (e i)
  have hA : Spread A k d := reindex H e
  let supp (i : Fin (6*q) × Fin b) := univ.filter fun v => A i v ≠ 0
  let s (i : Fin (6*q)) := univ.biUnion fun j => supp (i,j)
  have hsmall (i : Fin (6*q)) : (s i).card ≤ 3*b := by
    have h := card_biUnion_le_card_mul univ (fun j => supp (i,j)) 3
      (fun j _ => (hrow (e (i,j))).le)
    simpa only [card_univ,Fintype.card_fin,Nat.mul_comm b] using h
  have hzero (i : Fin (6*q)) (j : Fin b) (v : Var q) (hv : v ∉ s i) : A (i,j) v = 0 := by
    by_contra hn
    exact hv (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  obtain ⟨r,S,hvars,hD,hbad,hcount,hm⟩ := system A hA s (fun i => by
    have := hsmall i
    omega) hzero (by omega) ha (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      omega)
  refine ⟨hd,hdq,hqd,A,r,S,?_,?_,?_,hA,hD,hbad,hcount,?_⟩
  · intro v
    exact (card_equiv e (fun i => by simp [A])).trans (hreg v)
  · intro i c
    refine ⟨π (c,(e i).1) (e i).2, by simp [A,rows,edge], ?_⟩
    intro j hj
    simpa [A,rows,edge,eq_comm] using hj
  · rw [hvars]
    exact hsmall
  · have heq : (fun a b : Var q => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Var q)) := Subsingleton.elim _ _
    rw [heq] at hm
    exact hm

end DirectedSteiner.Models.Parity.Sparse
