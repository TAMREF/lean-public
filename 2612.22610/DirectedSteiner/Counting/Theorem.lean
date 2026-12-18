import DirectedSteiner.Counting.Complete

/-! Theorem 8.1 in normalized and integral units. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable [Fintype W] [Fintype C] [Nonempty C] [Fintype Z] [∀ i, Fintype (V i)]
    {P : Protocol V Z W C B} {A : Finset (Edge V Z W C)} {η₀ η₁ δ : ℝ}

theorem counting (H : P.Laws η₀ η₁) :
    (∀ v, P.witness v → ∃ A, P.graph.Tree A ∧ P.graph.Spans A ∧ P.normalized A = h) ∧
    (∀ A, P.graph.Valid A → (∃ R, P.Pruning A R) ∧
      (threshold h W C η₀ η₁ * P.normalized A < P.graph.fraction A →
        ∀ R, ∀ hp : P.Pruning A R, Found hp.2.1.1)) := by
  constructor
  · intro v hv
    obtain ⟨S,t,f,_,c⟩ := complete H v hv
    exact ⟨S,t,f,c⟩
  · intro A ok
    exact ⟨P.graph.prune ok,fun hf _ hp => recovery H hp hf⟩

theorem common_error (H : P.Laws δ δ)
    (hd : 1 / (Fintype.card (Terminal h W C):ℝ) ≤ δ) (ok : P.graph.Valid A)
    (hf : 2 * δ * P.normalized A < P.graph.fraction A) :
    ∃ z v, P.Path A z v ∧ P.witness v :=
  sound H ok (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (threshold_le hd)
    (by unfold normalized; positivity)) hf)

omit [Nonempty C] in
theorem vertices :
    Fintype.card (Node V Z W C) =
    (∑ j : Fin (h+1), Fintype.card Z ^ j.val) +
    ((∑ i : Fin h, Fintype.card Z ^ i.val * Fintype.card (V i)) +
      (Fintype.card (Terminal h W C) + Fintype.card (Terminal h W C) * (2*h))) := by
  simp only [Node,State,Decision,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]

omit [Nonempty C] in
theorem vertices_bound {D : ℕ} (hd : ∀ i, Fintype.card (V i) ≤ D) (hz : 0 < Fintype.card Z) :
    Fintype.card (Node V Z W C) ≤ (h+1)*Fintype.card Z ^ h +
      (h * (Fintype.card Z ^ h * D) + Fintype.card (Terminal h W C) * (2*h+1)) := by
  rw [vertices]
  apply Nat.add_le_add
  · apply (sum_le_sum (s:=univ) (g:=fun _ : Fin (h+1) => Fintype.card Z^h)
      (fun i _ => Nat.pow_le_pow_right hz (show i.val ≤ h by omega))).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  · apply Nat.add_le_add
    · apply (sum_le_sum (s:=univ) (g:=fun _ : Fin h => Fintype.card Z^h * D)
        (fun i _ => Nat.mul_le_mul (Nat.pow_le_pow_right hz i.isLt.le) (hd i))).trans
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    · exact le_of_eq (by ring)

theorem scale_bound (H : P.Laws η₀ η₁) : normalizer h W ≤ Fintype.card (Node V Z W C) := by
  calc
    _ ≤ Fintype.card W ^ h := Nat.pow_le_pow_right H.pos (Nat.sub_le ..)
    _ ≤ Fintype.card (Terminal h W C) := by
      rw [count_terminals]
      exact Nat.le_mul_of_pos_left _ Fintype.card_pos
    _ ≤ _ := Fintype.card_le_of_injective _ P.graph.term.injective

omit [Nonempty C] [Fintype Z] [∀ i, Fintype (V i)] in
theorem price_bound (H : P.Laws η₀ η₁) (j : ℕ) : price h W j ≤ normalizer h W := by
  unfold price
  split
  · exact Nat.pow_le_pow_right H.pos (Nat.sub_le ..)
  · exact Nat.zero_le _

end DirectedSteiner.Protocol
