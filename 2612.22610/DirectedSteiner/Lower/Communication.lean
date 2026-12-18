import DirectedSteiner.Lower.SelectLift
import DirectedSteiner.Lower.EnvelopeZero
import DirectedSteiner.Lower.Simultaneous

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

def ProtocolsAt (n k S : ℕ) (ρ : ℝ) :=
  ∀ (X T : Type) [Fintype X] [Fintype T] (G : Layered X T),
    Fintype.card X ≤ n → Fintype.card T ≤ k → 0 < Fintype.card T →
    (∀ v, G.degree v ≤ 3) → G.Spans G.arcs →
    ∀ Γ : ℕ, 2 ≤ Γ →
    ∃ (b : ℕ) (r E : Type) (fr : Fintype r) (a : AddCommGroup E) (m : Module ℝ E),
      letI : Fintype r := fr
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      2^b*(Fintype.card r + 1) ≤ S ∧ Selects G (TwoPrices Γ) ρ b r E

private theorem leaves (r : Type) [Fintype r] (b : ℕ) :
    Fintype.card (Option r × Transcript b) = 2^b * (Fintype.card r + 1) := by
  simp [Transcript,mul_comm]

theorem communication {ξ : ℝ} (hx : 0 < ξ) (hu : ξ < 1/2) :
    ∃ (A : ℝ) (C : ℕ), 0 < A ∧ 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ L : ℕ, let p := 6*q
               let g := stageLoss A p
               (C:ℝ)*p*g*lg p ≤ L →
               ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
                 letI : Fintype X := fx
                 letI : Fintype T := ft
                 2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^C ∧
                 (∀ v, G.degree v ≤ 3) ∧ G.Spans G.arcs ∧
                 ∀ Γ : ℕ, 2 ≤ Γ → Γ^(C*p*g) ≤ Fintype.card X →
                   ∀ (b : ℕ) (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
                   Selects G (TwoPrices Γ) ((1-ξ)*Γ) b r E →
                   (p:ℝ)*lg (Fintype.card X) ≤ C*((b:ℝ)+lg (Fintype.card r+1)) := by
  obtain ⟨A,C,hA,hC,H⟩ := simultaneous_models hx hu
  refine ⟨A,C,hA,hC,?_⟩
  filter_upwards [H] with q h L p g hL
  obtain ⟨⟨X,T,fx,ft,G,_,_,hn,hupper,hdeg,hs,_,_,_,hard,_⟩,_⟩ := h L hL
  refine ⟨X,T,fx,ft,G,hn,hupper,hdeg,hs,?_⟩
  intro Γ hΓ hg b r E _ _ _ scheme
  have hr : 0 < (1-ξ)*(Γ:ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr (by omega))
  have bound := (hard Γ hΓ hg).1 _ ℝ (.inl (select_lift hs hr scheme))
  rw [leaves] at bound
  have hnpos : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  apply two_mono.le_iff_le.mp
  rw [mul_comm (p:ℝ),← two_pow,two_log hnpos,mul_comm (C:ℝ),← two_pow,
    two_add,two_nat,two_log (by positivity)]
  exact_mod_cast bound

theorem protocol_suffices {n k S : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) (h : ProtocolsAt n k S ρ) :
    SufficesAt n k S ρ := by
  intro X T _ _ G hn hk ht hd hs Γ hΓ
  obtain ⟨b,r,E,fr,ae,me,hsize,Y⟩ := h X T G hn hk ht hd hs Γ hΓ
  let _ := fr
  let _ := ae
  let _ := me
  exact ⟨Option r × Transcript b, ℝ, inferInstance, inferInstance, inferInstance,
    (leaves r b).trans_le hsize, .inl (select_lift hs (by linarith) Y)⟩

theorem protocol_size :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ k S : ℕ, 2 ≤ k → k ≤ n →
      ∀ ρ : ℝ, 1 ≤ ρ → ProtocolsAt n k S ρ →
        lg n * lg k / two (A * (lg (lg (4 * lg n)))^2) ≤ lg (max n S) * lg (2*ρ) := by
  obtain ⟨A,hA,H⟩ := envsize_one
  refine ⟨A,hA,?_⟩
  filter_upwards [H] with n h k S hk hkn ρ hρ sel
  exact h k S hk hkn ρ hρ (.inl (protocol_suffices hρ sel))

theorem protocol_size_zero :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ k S : ℕ, 2 ≤ k → k ≤ n →
      ∀ ρ : ℝ, 1 ≤ ρ → ProtocolsAt n k S ρ →
        lg n * lg k / two (A * SAT.shape (lg (4 * lg n))) ≤ lg (max n S) * lg (2*ρ) := by
  obtain ⟨A,hA,H⟩ := envsize_zero
  refine ⟨A,hA,?_⟩
  filter_upwards [H] with n h k S hk hkn ρ hρ sel
  exact h k S hk hkn ρ hρ (.inl (protocol_suffices hρ sel))

end DirectedSteiner.Lower
