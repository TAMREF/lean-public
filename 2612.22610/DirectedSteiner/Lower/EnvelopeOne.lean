import DirectedSteiner.Lower.BudgetOne
import DirectedSteiner.Lower.CombinedGraph

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Decoding.Fast

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

theorem envsize_one :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ k S : ℕ, 2 ≤ k → k ≤ n →
      ∀ ρ : ℝ, 1 ≤ ρ → (SufficesAt n k S ρ ∨ DiscountsAt n k S ρ ∨ AvailabilityAt n k S ρ) →
        lg n * lg k / two (A * (lg (lg (4 * lg n)))^2) ≤ lg (max n S) * lg (2*ρ) := by
  obtain ⟨D,s₀,hD,supplyD⟩ := supply
  let k := 100000000*8*Models.Parity.Sparse.scale 8
  apply budget_transfer hD (show 1 ≤ k by change 0 < k; unfold k Models.Parity.Sparse.scale; positivity)
  filter_upwards [combined_graph (by norm_num : (0:ℝ) < 1/2) le_rfl (by decide : 4 ≤ 8)
    (by norm_num),eventually_ge_atTop s₀,eventually_ge_atTop (1:ℕ)] with q graph hq hq'
  intro L U p hU hL hb
  have hp : 0 < p := by unfold p; omega
  have hup : 0 < U := by have := SAT.bits_lower hp; omega
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hs : s₀ ≤ p*p*L := (show s₀ ≤ p by unfold p; omega).trans
    ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_right _ hl))
  obtain ⟨P⟩ := supplyD _ hs U hup
  have cost := Nat.mul_le_mul_left (p*U) P.cost
  obtain ⟨⟨X,T,fx,ft,G,K,O,hlo,hhi,ht,ht',rest⟩,_⟩ :=
    graph L U hU hL P.K P.Z P.W P.f P.d 2 P.m P.μ P.z P.l P.code P.enc P.reader
      P.hl P.hq P.slots P.length P.alphabet (cost.trans hb)
  exact ⟨X,T,fx,ft,G,K,O,hlo,hhi,ht,ht'.trans (Nat.pow_le_pow_right (by decide) cost),rest⟩

end DirectedSteiner.Lower
