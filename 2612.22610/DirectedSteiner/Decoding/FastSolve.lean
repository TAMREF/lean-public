import DirectedSteiner.Decoding.FastTrial
import DirectedSteiner.Decoding.FastSupply

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Decoding.Fast
open Tradeoff Fixed.Syndrome

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

theorem sdproduct_one :
    ∃ (D s₁ : ℕ) (get : ∀ s, s₁ ≤ s → ∀ u, 0 < u → Setup D s u)
      (C : ℝ), 1 ≤ D ∧ 0 < C ∧
      ∀ (B : Bounds) (A : Algorithm B) (θ : ℝ), 0 < θ → θ ≤ 1 → Product C B θ →
      ∃ s₀ : ℕ,
        (∀ s r : ℕ, ∀ hr : r ≤ s, ∀ (v : ℕ) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2),
          let R := solve get A hr v Y b s₀
          Fixed.Transfer.solves (∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = b) R ∧
          (A.Deterministic → R.Deterministic)) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℕ in atTop, ∀ r : ℕ, ∀ hr : r ≤ s,
          ∀ (v : ℕ) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2),
            let R := solve get A hr v Y b s₀
            ∀ w, (R.steps w:ℝ) ≤ two (δ*s) := by
  obtain ⟨D,s₁,hD,H⟩ := supply
  let get := fun s hs u hu => Classical.choice (H s hs u hu)
  obtain ⟨C,hC,hw⟩ := window hD
  refine ⟨D,s₁,get,C,hD,hC,?_⟩
  intro B A θ hθ hu hprod
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (hw B θ hθ hu hprod)
  refine ⟨s₀,?_,?_⟩
  · intro s r hr v Y b
    dsimp only [solve]
    split
    · rename_i h
      obtain ⟨hz,ht⟩ := hs₀ s h.2
      have hc := batch_bound (get s h.1) A hr v Y b hz ht
      exact ⟨hc.1,hc.2.1⟩
    · refine ⟨⟨?_,?_⟩,fun _ => inferInstanceAs (Subsingleton Unit)⟩
      · rintro _ ⟨U,hU⟩
        exact ⟨U,(mem_filter.mp hU).2⟩
      · rintro ⟨U,hU⟩
        have ha (w : (brute v Y b).Tape) : (brute v Y b).accept w :=
          ⟨U,mem_filter.mpr ⟨mem_univ _,hU⟩⟩
        unfold Often
        rw [filter_true_of_mem (fun w _ => ha w),card_univ]
        omega
  · intro δ hd
    filter_upwards [subexp hD hd,eventually_ge_atTop s₀,eventually_ge_atTop s₁]
      with s hb hs hs' r hr v Y b
    have he : solve get A hr v Y b s₀ = batch (get s hs') A hr v Y b := by
      rw [solve,dite_eq_left ⟨hs',hs⟩]
    let ok (Z : Decision) := ∀ w, (Z.steps w:ℝ) ≤ two (δ*s)
    change ok (solve get A hr v Y b s₀)
    rw [he]
    intro w
    obtain ⟨hz,ht⟩ := hs₀ s hs
    apply le_trans _ (two_mono.monotone hb)
    rw [show (10000:ℝ)*cap D s = (↑(10000*cap D s:ℕ):ℝ) by rw [Nat.cast_mul,Nat.cast_ofNat],two_nat]
    exact_mod_cast (batch_bound (get s hs') A hr v Y b hz ht).2.2 w

end DirectedSteiner.Decoding.Fast
