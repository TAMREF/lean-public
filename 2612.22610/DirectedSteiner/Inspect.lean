import DirectedSteiner.Counting.Theorem
import DirectedSteiner.MasterCounting

/-! Implement witness inspection on the retained final histories.
The number of predicate evaluations is bounded by the number of states. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable [Fintype W] [Fintype Z] [Fintype C] [∀ i, Fintype (V i)]
    (P : Protocol V Z W C B)

def retained {A : Finset (Edge V Z W C)} (ok : P.graph.Valid A) :=
  (P.graph.prune ok).choose

omit [Fintype Z] [Fintype C] [∀ i, Fintype (V i)] in
theorem retained_spec {A : Finset (Edge V Z W C)} (ok : P.graph.Valid A) :
    P.Pruning A (P.retained ok) := (P.graph.prune ok).choose_spec

def candidates (A : Finset (Edge V Z W C)) : Finset (History V) :=
  if ok : P.graph.Valid A then
    univ.image (reading (P.retained_spec ok).2.1.1)
  else ∅

def inspect (A : Finset (Edge V Z W C)) := (P.candidates A).filter P.witness

omit [Fintype C] [∀ i, Fintype (V i)] in
theorem candidates_card (A : Finset (Edge V Z W C)) :
    (P.candidates A).card ≤ Fintype.card Z ^ h := by
  unfold candidates
  split
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_coe]
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_fun,Fintype.card_fin])
  · simp

theorem inspections (A : Finset (Edge V Z W C)) :
    (P.candidates A).card ≤ Fintype.card (Node V Z W C) :=
  (P.candidates_card A).trans (by
    have he := Fintype.card_le_of_injective _ (final_inj (V:=V) (Z:=Z) (W:=W) (C:=C))
    rw [Fintype.card_fun,Fintype.card_fin] at he
    exact he)

variable {P} {A : Finset (Edge V Z W C)} {v : History V}

omit [Fintype C] [∀ i, Fintype (V i)] in
theorem verified (hv : v ∈ P.inspect A) : P.witness v ∧ ∃ z, P.Path A z v := by
  rw [inspect,mem_filter] at hv
  obtain ⟨hm,hv⟩ := hv
  refine ⟨hv,?_⟩
  unfold candidates at hm
  split at hm
  · rename_i ok
    obtain ⟨z,_,rfl⟩ := mem_image.mp hm
    have hp := P.retained_spec ok
    have q := reading_path hp.2.1.1 z
    exact ⟨z.val,fun i => ⟨(q i).1,hp.1 (q i).2.1,hp.1 (q i).2.2⟩⟩
  · cases notMem_empty _ hm

variable [Nonempty C] {η₀ η₁ δ : ℝ}

theorem detects (H : P.Laws η₀ η₁) (ok : P.graph.Valid A)
    (hf : threshold h W C η₀ η₁ * P.normalized A < P.graph.fraction A) :
    (P.inspect A).Nonempty := by
  have hp := P.retained_spec ok
  obtain ⟨z,hz⟩ := recovery H hp hf
  refine ⟨_,mem_filter.mpr ⟨?_,hz⟩⟩
  rw [candidates,dite_eq_left ok]
  exact mem_image_of_mem _ (mem_univ z)

theorem integral_detects (H : P.Laws δ δ) (hd : 1 / (Fintype.card (Terminal h W C):ℝ) ≤ δ)
    (ok : P.graph.Valid A) (hs : P.graph.Spans A)
    (hf : 3 * δ * (P.graph.cost A:ℝ) < normalizer h W) : (P.inspect A).Nonempty := by
  have : Nonempty (Terminal h W C) := Fintype.card_pos_iff.mp H.terminals
  apply detects H ok
  rw [P.graph.full hs,normalized,← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr H.positive),one_mul]
  have ht : threshold h W C δ δ ≤ 3*δ := (threshold_le hd).trans
    (mul_le_mul_of_nonneg_right (by norm_num) H.nonnegative₀)
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_lt hf

theorem unit_detects (H : P.Laws δ δ) (hd : 1 / (Fintype.card (Terminal h W C):ℝ) ≤ δ)
    {D : Finset P.UnitEdge} (ok : P.unitGraph.Valid D) (hs : P.unitGraph.Spans D)
    (hf : 3 * δ * (D.card:ℝ) < P.scale) : (P.inspect (P.denormalize D)).Nonempty := by
  apply integral_detects H hd (Ports.projected _)
    (fun t => Ports.project_reaches _ ok (hs t))
  have h₀ : 0 < (Ports.factor (Ports.n (Node V Z W C)) : ℝ) :=
    Nat.cast_pos.mpr (Ports.factor_pos P.graph)
  apply lt_of_mul_lt_mul_left _ h₀.le
  rw [scale,Nat.cast_mul] at hf
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (by
    exact_mod_cast Ports.project_cost P.graph D) (by have := H.nonnegative₀; positivity)).trans_lt hf

end DirectedSteiner.Protocol
