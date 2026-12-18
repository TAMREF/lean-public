import DirectedSteiner.Lower.SharedGraph
import DirectedSteiner.Lower.GapProbability
import DirectedSteiner.Lower.Menus

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding Models
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 65536

theorem expanded_menus {ξ : ℝ} (hx : 0 < ξ) (hu : ξ < 1/2) :
    ∃ (A c : ℝ) (C : ℕ), 0 < A ∧ 0 < c ∧ 0 < C ∧
      ∀ u : ℝ, 0 < u → u < 1 → ∀ᶠ q : ℕ in atTop,
        ∀ L : ℕ, let p := 6*q
        ∀ g : ℕ, rapidLoss A p ≤ g → (C:ℝ)*p*g*lg p ≤ L →
        ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
          letI : Fintype X := fx
          letI : Fintype T := ft
          let n := Fintype.card X
          let N := 2^L
          let z := two (c*u*p*lg n)
          let R := two (u*L)
          2^L ≤ n ∧ n ≤ (2^L)^C ∧ (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
          ∀ Γ : ℕ, 2 ≤ Γ → Γ^(C*p*g) ≤ n →
          let ρ := (1-ξ)*Γ
          ∃ w : Strings N → X × X → ℝ, (∀ y, TwoPrices Γ (w y)) ∧
            Thin G w ρ (2*z) R ∧
            (∃ b : ℕ, IsLeast {j | CoversAll G w ρ z j} b ∧
              (N:ℝ)-R ≤ b ∧ b ≤ N ∧ CoversAll G w 1 z N) ∧
            (∀ (J : Type) [Fintype J] (μ : J → ℝ), (∀ j, 0 ≤ μ j) → (∑ j, μ j) = 1 →
              ∀ ok : J → (X × X → ℝ) → Prop, (∀ j, LocalCommon G (ok j) ρ z) →
              (∑ j, μ j * (univ.filter fun y => ok j (w y)).card) /
                (Fintype.card (Strings N) : ℝ) ≤ two (-(N:ℝ)+R)) ∧
            ∀ (d : ℕ) (P : Moments X T → Prop),
              ((P = SA G d ∧ (Fintype.card (SAIndex X T d):ℝ) ≤ z) ∨
               (P = SOS G d ∧ (Fintype.card (SOSIndex X T d):ℝ) ≤ z)) →
              1 - two (-(N:ℝ)+R) ≤
                ((univ.filter fun y => ∃ v, P v ∧ ∃ r : ℝ,
                  (∀ B, G.Valid B → G.Spans B → r ≤ ∑ e ∈ B, w y e) ∧
                  ρ * bill G v (w y) < r).card:ℝ) /
                  Fintype.card (Strings N) := by
  obtain ⟨A,c,C,hA,hc,hC,shared⟩ := shared_graph hx hu
  refine ⟨A,c,C,hA,hc,hC,?_⟩
  intro u hu₀ hu₁
  filter_upwards [shared u hu₀ hu₁] with q hgraph L p g hg hl
  obtain ⟨I,X,T,fi,fx,ft,d,S,G,K,O,f,v,hn,hN,hdeg,hspan,_,_,_,hs⟩ :=
    hgraph L g hg hl
  let _ := fi
  let _ := fx
  let _ := ft
  refine ⟨X,T,fx,ft,G,hn,hN,hdeg,hspan,?_⟩
  intro Γ hΓ hfit ρ
  have ha : (Γ:ℝ)^(C*p*g) ≤ Fintype.card X := by exact_mod_cast hfit
  have ht := (hs.2.2.2.2.1 Γ hΓ ha).2.2
  have hn₁ : (1:ℝ) ≤ Fintype.card X := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=L)).trans hn
  have hlog : 0 ≤ lg (Fintype.card X) := by
    apply (two_le (zero_lt_one.trans_le hn₁)).mp
    rwa [two_zero]
  have hz : 1 ≤ two (c*u*p*lg (Fintype.card X)) := by
    rw [← two_zero]
    apply two_mono.monotone
    positivity
  have hr : 1 ≤ ρ := by
    change 1 ≤ (1-ξ)*(Γ:ℝ)
    have hΓ' : (2:ℝ) ≤ Γ := by exact_mod_cast hΓ
    nlinarith only [hu,hΓ']
  have hprices (y) : TwoPrices Γ (S.prices f Γ y) := by
    intro e
    unfold Blocks.prices
    split <;> simp
  have hnonneg (y e) : 0 ≤ S.prices f Γ y e := by
    rcases hprices y e with h|h <;> rw [h] <;> positivity
  refine ⟨S.prices f Γ,hprices,ht,menu_bit_bounds hspan hz hr hnonneg ht,?_,?_⟩
  · intro J _ μ hμ hsum ok hok
    exact menu_random μ hμ hsum hz ht ok hok
  · intro l P hp
    exact hierarchy_probability hz ht hp

end DirectedSteiner.Lower.Flow
