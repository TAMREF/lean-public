import DirectedSteiner.Counting.Theorem
import DirectedSteiner.Counting.Routing
import DirectedSteiner.Counting.Sharp

/-! Theorem 8.1 and Lemma 8.2. The construction and both solution
maps are explicit. The normalized graph uses integral prices throughout. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable [Fintype W] [Fintype C] [Fintype Z] [∀ i, Fintype (V i)]
    (P : Protocol V Z W C B)

abbrev UnitNode := Ports.Vertex P.graph
abbrev UnitEdge := Ports.Wire P.graph

def unitGraph := Ports.graph P.graph

def scale (_P : Protocol V Z W C B) := Ports.factor (Fintype.card (Node V Z W C)) * normalizer h W

def denormalize (P : Protocol V Z W C B) (D : Finset P.UnitEdge) :=
  Ports.project P.graph D

theorem unit_feasible : P.unitGraph.Spans P.unitGraph.arcs := by
  have h := Ports.expand_spans P.graph P.feasible
  have ok := Ports.expand_valid P.graph (P.graph.valid_iff.mpr (Subset.refl _))
  exact fun t => (h t).mono ((Ports.graph P.graph).valid_iff.mp ok)

variable {P} {η₀ η₁ δ : ℝ} {D : Finset P.UnitEdge}

theorem scale_pos (H : P.Laws η₀ η₁) : 0 < P.scale :=
  Nat.mul_pos (Ports.factor_pos P.graph) H.positive

theorem unit_complete (H : P.Laws η₀ η₁) {v : History V} (hv : P.witness v) :
    ∃ D, P.unitGraph.Tree D ∧ P.unitGraph.Spans D ∧ D.card ≤ P.scale*(h+1) := by
  obtain ⟨A,ht,hs,hc,_⟩ := complete H v hv
  have ok := Ports.expand_valid P.graph ht.1
  obtain ⟨R,hsub,htr,hr⟩ := P.unitGraph.prune ok
  refine ⟨R,htr,fun t => (hr _).mpr (Ports.expand_spans P.graph hs t),?_⟩
  apply (card_le_card hsub).trans
  apply (Ports.expand_cost P.graph A).trans
  rw [hc,scale,Nat.mul_succ]
  apply Nat.add_le_add
  · exact le_of_eq (by ring)
  · exact Nat.le_mul_of_pos_right _ H.positive

theorem projection (H : P.Laws η₀ η₁) (D : Finset P.UnitEdge) :
    P.normalized (P.denormalize D) ≤ (D.card:ℝ) / P.scale := by
  have hb := Ports.project_cost P.graph D
  rw [normalized,div_le_div_iff₀ (Nat.cast_pos.mpr H.positive) (Nat.cast_pos.mpr (scale_pos H))]
  apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_le_mul_right (normalizer h W) hb) |>.trans_eq
    (Nat.cast_mul ..))
  rw [scale,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,denormalize]
  exact le_of_eq (by ring)

variable [Nonempty C]

theorem unit_sound (H : P.Laws η₀ η₁) (ok : P.unitGraph.Valid D)
    (hf : (D.card:ℝ) < P.scale * P.unitGraph.fraction D / threshold h W C η₀ η₁) :
    ∃ z v, P.Path (P.denormalize D) z v ∧ P.witness v := by
  have hc := (lt_div_iff₀ H.threshold_pos).mp hf
  have he : threshold h W C η₀ η₁ * ((D.card:ℝ)/P.scale) < P.unitGraph.fraction D := by
    rw [← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr (scale_pos H)),mul_comm,
      mul_comm (P.unitGraph.fraction D)]
    exact hc
  exact sound H (Ports.projected P.graph)
    ((lt_of_le_of_lt (mul_le_mul_of_nonneg_left (projection H D) H.threshold_pos.le) he).trans_le
      (Ports.project_fraction P.graph ok))

/-- The scaling integer and the graph are functions of the explicit input.
The polynomial size bound includes the isolated placeholders. -/
theorem bounded (H : P.Laws η₀ η₁) :
    0 < P.scale ∧
    Fintype.card P.UnitNode ≤ Ports.sizeBound (Fintype.card (Node V Z W C)) ∧
    (∀ x, P.unitGraph.degree x ≤ 3) ∧
    (∀ D, P.unitGraph.cost D = D.card) ∧ P.unitGraph.Spans P.unitGraph.arcs ∧
    (∀ v, P.witness v → ∃ D, P.unitGraph.Tree D ∧ P.unitGraph.Spans D ∧ D.card ≤ P.scale*(h+1)) ∧
    (∀ D, P.unitGraph.Valid D →
      (D.card:ℝ) < P.scale * P.unitGraph.fraction D / threshold h W C η₀ η₁ →
      ∃ z v, P.Path (P.denormalize D) z v ∧ P.witness v) := by
  exact ⟨scale_pos H,Ports.vertices P.graph (fun j => (price_bound H j).trans (scale_bound H)),
    Ports.degree P.graph,Ports.unit_cost P.graph,P.unit_feasible,
    fun _ hv => unit_complete H hv,fun _ => unit_sound H⟩

theorem common_unit (H : P.Laws δ δ) (hd : 1 / (Fintype.card (Terminal h W C):ℝ) ≤ δ)
    (ok : P.unitGraph.Valid D) {a : ℝ} (ha : 2 ≤ a)
    (hf : (D.card:ℝ) < P.scale * P.unitGraph.fraction D / (a*δ)) :
    ∃ z v, P.Path (P.denormalize D) z v ∧ P.witness v := by
  apply unit_sound H ok
  apply hf.trans_le
  exact div_le_div_of_nonneg_left (by unfold Layered.fraction; positivity) H.threshold_pos
    ((threshold_le hd).trans (mul_le_mul_of_nonneg_right ha H.nonnegative₀))

end DirectedSteiner.Protocol
