import DirectedSteiner.Lower.MomentSystem

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow

variable {X T : Type} [Fintype X] [Fintype T]
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem table_bounds {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n) :
    (t+1)*(n*n)+1 ≤ n^5 ∧
    1+(2*((t+1)*(n*n))+(t*(n*n)+(n+2*(t*n)))) ≤ n^7 := by
  have h : 0 < n := by omega
  have h₁ : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right h (by decide)
  have h₃ : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have h₄ : 16 ≤ n^4 := Nat.pow_le_pow_left hn 4
  have hc₁ := Nat.mul_le_mul_right (n*n) ht
  have hc₂ := Nat.mul_le_mul_right n ht
  constructor
  · calc
      _ ≤ 4*n^3 := by linarith only [hn,h₁,h₂,hc₁]
      _ ≤ n^2*n^3 := Nat.mul_le_mul_right _ h₃
      _ = _ := by ring
  · calc
      _ ≤ 16*n^3 := by linarith only [hn,h₁,h₂,hc₁,hc₂]
      _ ≤ n^4*n^3 := Nat.mul_le_mul_right _ h₄
      _ = _ := by ring

theorem monomial_count (V : Type) [Fintype V] (d : ℕ) :
    Fintype.card (Mono V d) ≤ (Fintype.card V + 1)^d := by
  let e (A : Mono V d) : ↥A.val ≃ Fin A.val.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let encode (A : Mono V d) (i : Fin d) : Option V :=
    if h : i.val < A.val.card then some ((e A).symm ⟨i.val,h⟩).val else none
  have recover (A : Mono V d) (v : V) : v ∈ A.val ↔ ∃ i, encode A i = some v := by
    constructor
    · intro hv
      let j := e A ⟨v,hv⟩
      refine ⟨⟨j.val,j.isLt.trans_le A.property⟩,?_⟩
      change (if h : j.val < A.val.card then some ((e A).symm ⟨j.val,h⟩).val else none) = _
      rw [dite_eq_left j.isLt]
      change some ((e A).symm (e A ⟨v,hv⟩)).val = _
      rw [Equiv.symm_apply_apply]
    · rintro ⟨i,hi⟩
      unfold encode at hi
      split at hi
      · rename_i h
        rw [← Option.some.inj hi]
        exact ((e A).symm ⟨i.val,h⟩).property
      · contradiction
  have hinj : Function.Injective encode := by
    intro A B h
    apply Subtype.ext
    ext v
    rw [recover,recover,h]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using
    Fintype.card_le_of_injective encode hinj

theorem level_size (G : Layered X T) (hn : 2 ≤ Fintype.card X) (d : ℕ) :
    Fintype.card (SAIndex X T d) ≤ (Fintype.card X)^(20*(d+1)) ∧
    Fintype.card (SOSIndex X T d) ≤ (Fintype.card X)^(20*(d+1)) := by
  let n := Fintype.card X
  have h₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have bounds := table_bounds hn (Fintype.card_le_of_embedding G.term)
  have hv : Fintype.card (Var X T) + 1 ≤ n^5 := by
    simp only [Var,Fintype.card_prod,Fintype.card_option]
    exact bounds.1
  have hr : Fintype.card (Row X T) ≤ n^7 := by
    simp only [Row,Var,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
      Fintype.card_bool,Fintype.card_option]
    exact bounds.2
  have hm := (monomial_count (Var X T) d).trans (Nat.pow_le_pow_left hv d)
  constructor
  · simp only [SAIndex,Fintype.card_prod]
    apply (Nat.mul_le_mul hr (Nat.mul_le_mul hm hm)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right h₀ (by omega)
  · simp only [SOSIndex,Fintype.card_prod]
    apply (Nat.mul_le_mul hm hr).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right h₀ (by omega)

end DirectedSteiner.Lower.Flow
