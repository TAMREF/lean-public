import DirectedSteiner.Lower.Family
import DirectedSteiner.Lower.PortRank

/-! A graph-size formulation lower bound with two positive prices on
layered graphs of total degree at most three. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Models Models.Parity.Sparse Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem translate {L q b d n m : ℕ}
    (hlin : q ≤ 4 * scale b * d) (hn : n ≤ ((2:ℕ)^L)^(3*b*5*10))
    (h : ((2:ℕ)^L)^d ≤ m^20) :
    n^q ≤ m^(12000*b*scale b) := by
  apply (Nat.pow_le_pow_left hn q).trans
  rw [← pow_mul]
  apply (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^L)
    (Nat.mul_le_mul_left (3*b*5*10) hlin)).trans
  rw [show 3*b*5*10*(4*scale b*d) = d*(600*b*scale b) by ring,pow_mul]
  exact (Nat.pow_le_pow_left h _).trans_eq (by rw [← pow_mul]; congr 1; ring)

private theorem graph_sizes {p : ℕ} {V : Fin p → Type}
    {Z W C B : Type} [Fintype Z] [Fintype W] [Fintype C] [Nonempty C]
    [∀ i, Fintype (V i)] {P : Protocol V Z W C B} {α β : ℝ}
    (H : P.Laws α β) (big : 3 ≤ Fintype.card (Terminal p W C)) :
    Fintype.card (Terminal p W C) ≤ Fintype.card P.UnitNode ∧
      Fintype.card P.UnitNode ≤ (Fintype.card (Protocol.Node V Z W C))^10 := by
  have ht := Fintype.card_le_of_injective _ P.graph.term.injective
  exact ⟨Fintype.card_le_of_injective _ P.unitGraph.term.injective,
    (Protocol.bounded H).2.1.trans (Clique.port_size (big.trans ht))⟩

private theorem same_card_bound {X : Type} {n : ℕ} {i j : Fintype X}
    (h : @Fintype.card X i ≤ n) : @Fintype.card X j ≤ n := by
  rw [Subsingleton.elim j i]
  exact h

private theorem expanded_graph {p q b d L M : ℕ} {Γ ρ α β : ℝ}
    {I Z W C B : Type} [Fintype I] [Fintype Z] [Fintype W] [Fintype C]
    [Nonempty C] (S : Blocks I p d) {P : Protocol (S.Tuple (2^L)) Z W C B} (H : P.Laws α β)
    (hG : 2 ≤ Γ) (hlin : q ≤ 4 * scale b * d)
    (hL : M ≤ Fintype.card (Terminal p W C))
    (hk : 2^p ≤ Fintype.card (Terminal p W C)) (big : 3 ≤ Fintype.card (Terminal p W C))
    (hn : Fintype.card (Protocol.Node (S.Tuple (2^L)) Z W C) ≤ (2^L)^(3*b*5))
    (lower : ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
      HasFormulation P.unitGraph Γ ρ n E → (2^L)^d ≤ (Fintype.card n + 1)^20) :
    ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
      letI : Fintype X := fx
      letI : Fintype T := ft
      2 ≤ Γ ∧ M ≤ Fintype.card X ∧ 2^p ≤ Fintype.card T ∧
      (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
      ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
        HasFormulation G Γ ρ n E →
        (Fintype.card X)^q ≤ (Fintype.card n + 1)^(12000*b*scale b) := by
  obtain ⟨ht,hsize⟩ := graph_sizes H big
  refine ⟨P.UnitNode,Terminal p W C,inferInstance,inferInstance,P.unitGraph,
    hG,hL.trans ht,hk,Ports.degree P.graph,P.unit_feasible,?_⟩
  intro n E _ _ _ Y
  apply translate hlin _ (lower n E Y)
  apply hsize.trans
  rw [pow_mul _ (3*b*5)]
  exact Nat.pow_le_pow_left hn _

theorem graphs {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/2) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, ∀ M : ℕ,
      let Γ := (fuel (6*q):ℝ)
      ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
        letI : Fintype X := fx
        letI : Fintype T := ft
        2 ≤ Γ ∧ M ≤ Fintype.card X ∧ 2^(6*q) ≤ Fintype.card T ∧
        (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
        ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
          HasFormulation G Γ ((1-ξ)*Γ) n E →
          (Fintype.card X)^q ≤ (Fintype.card n + 1)^C := by
  let ζ := ξ/2
  have hz : 0 < ζ := half_pos hx
  have hz' : ζ ≤ 1/4 := by unfold ζ; linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (2/ζ)
  have hb' : 2 ≤ ζ * b := ((div_lt_iff₀' hz).mp hb).le
  have hb4 : 4 ≤ b := by
    have : 4 ≤ (b:ℝ) := by linarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg b)]
    exact_mod_cast this
  refine ⟨12000*b*scale b,by unfold scale; positivity,?_⟩
  filter_upwards [family hz hz' hb4 hb'] with q h M
  let p := 6*q
  let L := max (p^4) M
  obtain ⟨d,S,D,P,hp,hG,hm,hρ,hd,hu',hlin,hc,hN,H,htrue,hw,hfew,hk,hgap,hn⟩ :=
    h L (le_max_left ..)
  have hk' : 2^p ≤ Fintype.card (D.Sinks p) := by exact_mod_cast hk
  have big : 3 ≤ Fintype.card (D.Sinks p) := le_trans
    ((show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hp)) hk'
  have hL : M ≤ Fintype.card (D.Sinks p) := by
    have hs : 0 < p*p*L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ((pow_pos (by omega : 0 < p) 4).trans_le (le_max_left ..))
    have hy : L ≤ p*p*L := Nat.le_mul_of_pos_left L (Nat.mul_pos (by omega) (by omega))
    exact (le_max_right _ M).trans (hy.trans ((show p*p*L ≤ 4*(p*p*L) by omega).trans
      (D.lower.trans (D.tests_le hs))))
  refine expanded_graph (L:=L) S H hG hlin hL hk' big (same_card_bound hn) ?_
  intro n E _ _ _ Y
  have hey : 1-ξ = 1-2*ζ := by unfold ζ; ring
  rw [hey] at Y
  exact S.port_lower hd hu' hc hN H hw htrue
    (fun y => hfew (fun _ => y)) (by positivity) hk hG hm hρ hgap Y

end DirectedSteiner.Lower
