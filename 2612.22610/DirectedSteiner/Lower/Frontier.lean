import DirectedSteiner.Lower.Balance
import DirectedSteiner.Lower.LogOrder
import DirectedSteiner.Lower.LogPrice

/-! Section 18. No common LP or SDP can attain both bounds when
the two exponents sum to less than one. The graphs have degree
at most three and the large price is an integer power of two. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

theorem relax_factor {X T : Type} {G : Layered X T} {Γ ρ σ : ℝ} {n E : Type}
    [Fintype n] [AddCommGroup E] [Module ℝ E]
    (hΓ : 0 ≤ Γ) (hr : 0 < ρ) (hs : ρ ≤ σ)
    (H : HasFormulation G Γ ρ n E) : HasFormulation G Γ σ n E := by
  obtain ⟨L,b,Y,h⟩ := H
  refine ⟨L,b,Y,?_⟩
  intro w hw
  obtain ⟨f,u,hY,hZ⟩ := h w hw
  refine ⟨f,u,hY,?_⟩
  intro Z hp he q hq
  have hz : 0 ≤ ρ * (f Z + u) := by
    apply hZ Z hp he 0
    intro A _ _
    apply sum_nonneg
    intro e _
    rcases hw e with h|h
    · rw [h]; norm_num
    · rwa [h]
  exact (hZ Z hp he q hq).trans
    (mul_le_mul_of_nonneg_right hs (nonneg_of_mul_nonneg_right hz hr))

theorem frontier {η γ B : ℝ} (he : 0 ≤ η) (hg : 0 ≤ γ)
    (hs : η + γ < 1) (hb : 0 < B) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T) (t : ℕ),
        letI : Fintype X := fx
        letI : Fintype T := ft
        let N := Fintype.card X
        2^L ≤ N ∧ N ≤ (2^L)^C ∧ 2 ≤ 2^t ∧ 2^t ≤ N ∧
        (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ two (B * (lg N)^γ) →
        ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
          (HasFormulation G (2^t) ρ n E ∨ HasLinearFormulation G (2^t) ρ n E) →
          two (B * (lg N)^(1+η)) < Fintype.card n := by
  obtain ⟨C,hC,graphs⟩ := two_prices (by norm_num : (0:ℝ) < 1/2) le_rfl
  obtain ⟨d,hd,hbnd⟩ := balance_window he hg hs hb hC
  obtain ⟨M,hM⟩ := eventually_atTop.mp (graphs d hd)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbnd (M+1),eventually_gt_atTop (0:ℕ)] with L h hL
  obtain ⟨q,hq,hpow,hsize,hprice⟩ := h
  let p := 6*q
  let W := SAT.overhead (p*p*L)
  have hp : 0 < p := by unfold p; omega
  have hw : 0 < W := by unfold W SAT.overhead SAT.width; positivity
  obtain ⟨_,hW,X,T,fx,ft,G,hn,hu,_,hdeg,hsp,hgraph⟩ := hM q (by omega) L hpow
  let : Fintype X := fx
  let : Fintype T := ft
  obtain ⟨t,ht,htN,hgap⟩ := log_price hg hb hL hn hu (hprice W hW)
  have ht' : 2^t ≤ Fintype.card X :=
    (Nat.le_self_pow (show C*p*W ≠ 0 by positivity) _).trans htN
  refine ⟨X,T,fx,ft,G,t,hn,hu,ht,ht',hdeg,hsp,?_⟩
  intro ρ hr hs' n E _ _ _ H
  have hr' : ρ ≤ (1-(1/2:ℝ))*2^t := by
    rw [show 1-(1/2:ℝ) = 1/2 by norm_num]
    exact hs'.trans hgap
  apply log_order he hb hL hC hn hu hsize
  apply hgraph ((2:ℝ)^t) (by exact_mod_cast ht) (by exact_mod_cast htN) n E
  exact Or.inl (relax_factor (by positivity) hr hr' (H.elim id diagonal_lift))

end DirectedSteiner.Lower
