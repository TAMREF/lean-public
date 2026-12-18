import DirectedSteiner.Lower.Alphabets
import DirectedSteiner.Lower.Prices
import DirectedSteiner.Lower.Growing

/-! Section 20. The terminal bound is independent of the number of
choices at a state. Both vertex and terminal bounds hold on the same graph. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Models Models.Parity.Sparse Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem transfer_exponents {L q b d v m : ℕ}
    (hlin : q ≤ 4 * scale b * d) (hv : v ≤ (2^L)^(3*b*5*10))
    (h : (2^L)^d ≤ m^20) :
    v^q ≤ m^(12000*b*scale b) := by
  apply (Nat.pow_le_pow_left hv q).trans
  rw [← pow_mul]
  apply (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^L)
    (Nat.mul_le_mul_left (3*b*5*10) hlin)).trans
  rw [show 3*b*5*10*(4*scale b*d) = d*(600*b*scale b) by ring,pow_mul]
  exact (Nat.pow_le_pow_left h _).trans_eq (by rw [← pow_mul]; congr 1; ring)

private theorem variable_graph {p q b d L U : ℕ} {ξ m : ℝ}
    {I Z W C B : Type} [Fintype I] [Fintype Z] [Fintype W] [Fintype C] [Nonempty C]
    (S : Blocks I p d) {P : Protocol (S.Tuple (2^L)) Z W C B}
    (hp : 2 ≤ U) (hΓ : 2 ≤ (fuel U:ℝ)) (hm : 0 ≤ m) (hr : 0 < 1-ξ)
    (hd : 2 ≤ d) (hu : d ≤ Fintype.card I) (hlin : q ≤ 4 * scale b * d)
    (hc : ∀ x, 3 ≤ S.count x)
    (hN : Fintype.card I *
      (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^Fintype.card I⌉₊)^8 ≤ 2^L)
    (H : P.Laws (1/2^U) (1/2^U)) (htp : Truthful P) (hw : ∀ x, P.witness (S.history x))
    (few : ∀ y : Table I (2^L), Few P (S.negative y) (2^U) m)
    (hk : (2:ℝ)^U ≤ Fintype.card (Terminal p W C))
    (hupper : Fintype.card (Terminal p W C) ≤ 2^(p*U*SAT.overhead (p*p*L)))
    (hgap : (1-ξ)*fuel U*(p+2) ≤ fuel U*m / (1+3*(fuel U:ℝ)*m/2^U))
    (hn : Fintype.card (Protocol.Node (S.Tuple (2^L)) Z W C) ≤ (2^L)^(3*b*5)) :
    ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
      letI : Fintype X := fx
      letI : Fintype T := ft
      2 ≤ fuel U ∧ 2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^(12000*b*scale b) ∧
      2^U ≤ Fintype.card T ∧ Fintype.card T ≤ 2^(p*U*SAT.overhead (p*p*L)) ∧
      (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
      ∀ γ : ℝ, 2 ≤ γ → γ ≤ fuel U →
      ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
        HasFormulation G γ ((1-ξ)*γ) n E →
        (Fintype.card X)^q ≤ (Fintype.card n + 1)^(12000*b*scale b) := by
  have hk' : 2^U ≤ Fintype.card (Terminal p W C) := by exact_mod_cast hk
  have big : 3 ≤ Fintype.card (Terminal p W C) :=
    ((show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hp)).trans hk'
  have ht := Fintype.card_le_of_injective _ P.graph.term.injective
  have hv : Fintype.card P.UnitNode ≤ (2^L)^(3*b*5*10) := by
    apply (Protocol.bounded H).2.1.trans
    apply (Clique.port_size (big.trans ht)).trans
    rw [pow_mul _ (3*b*5)]
    exact Nat.pow_le_pow_left hn _
  have hsize : 3*b*5*10 ≤ 12000*b*scale b := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · exact (show 3*b*5*10 ≤ 12000*b by omega).trans
        (Nat.le_mul_of_pos_right _ (by unfold scale; positivity))
  refine ⟨P.UnitNode,Terminal p W C,inferInstance,inferInstance,P.unitGraph,
    by exact_mod_cast hΓ,S.alphabet_lower H (fun x => (by decide : 0 < 3).trans_le (hc x)),
    hv.trans (Nat.pow_le_pow_right (by positivity) hsize),hk',hupper,
    Ports.degree P.graph,P.unit_feasible,?_⟩
  intro γ hl hu' n E _ _ _ Y
  apply transfer_exponents hlin hv
  exact S.price_range hd hu hc hN H hw htp (fun y => few (fun _ => y))
    (by positivity) hk hΓ hm hr hgap hl hu' Y

private theorem match_fintype {X : Type} {n : ℕ} {i j : Fintype X}
    (h : @Fintype.card X i ≤ n) : @Fintype.card X j ≤ n := by
  rw [Subsingleton.elim j i]
  exact h

private theorem terminal_upper {p U L : ℕ} (hp : 0 < p) (hU : 0 < U)
    (hL : p*U*SAT.overhead (p*p*L) ≤ L) (D : SAT.Design (p*p*L) U) :
    Fintype.card (D.Sinks p) ≤ 2^(p*U*SAT.overhead (p*p*L)) := by
  have hl : 0 < L := lt_of_lt_of_le (by unfold SAT.overhead SAT.width; positivity) hL
  have hs : 0 < p*p*L := by positivity
  apply (D.sinks hs hp).trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_right _ (show 2 ≤ 402 by decide)).trans (SAT.pay_volume hs)

theorem budget_graph {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/2) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, ∀ L U : ℕ,
      16 * SAT.bits (6*q) ≤ U → (6*q)*U*SAT.overhead ((6*q)*(6*q)*L) ≤ L →
      ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
        letI : Fintype X := fx
        letI : Fintype T := ft
        2 ≤ fuel U ∧ 2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^C ∧
        2^U ≤ Fintype.card T ∧
        Fintype.card T ≤ 2^((6*q)*U*SAT.overhead ((6*q)*(6*q)*L)) ∧ (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
        ∀ γ : ℝ, 2 ≤ γ → γ ≤ fuel U →
        ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
          HasFormulation G γ ((1-ξ)*γ) n E →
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
  filter_upwards [repeated_family hz hz' hb4 hb',eventually_gt_atTop (0:ℕ)] with q h hq L U hU hL
  obtain ⟨d,S,D,P,hp,hG,hm,_,hd,hu',hlin,hc,hN,H,htrue,hw,hfew,hk,hgap,hn⟩ := h L U hU hL
  have hey : 1-2*ζ = 1-ξ := by unfold ζ; ring
  rw [hey] at hgap
  have hbU : 2 ≤ U := by have := SAT.bits_lower (show 0 < 6*q by omega); omega
  exact variable_graph (P:=P) S hbU hG hm (by linarith only [hu] : 0 < 1-ξ)
    hd hu' hlin hc hN H htrue hw hfew hk
    (terminal_upper (by omega) (by omega) hL D) hgap (match_fintype hn)

end DirectedSteiner.Lower
