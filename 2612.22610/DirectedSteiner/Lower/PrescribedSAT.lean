import DirectedSteiner.Lower.ThresholdWindow
import DirectedSteiner.Tradeoff.Attempt

noncomputable section
open Finset Filter
open scoped Classical
namespace DirectedSteiner.Tradeoff.Target
open SAT Reopt Reopt.Exact

set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 65536

theorem prescribed_sat (P : Target) :
    ∀ᶠ s : ℕ in atTop, ∃ v : P.Valid s, ∀ F : Formula s,
      let t := v.pair
      let M := 2^(t.u/2)
      let Q := t.data.reduction F t.h
      ∃ R : Reader Q,
      (∀ i z j, R.read i z j = Encoding.unqueried (z j)) ∧
      let n := Fintype.card ((layout R).Network M)
      let G := (Reopt.Exact.laws R).instanceAt M
      4*s ≤ n ∧ lg n ≤ t.timeExponent ∧ lg (Fintype.card (Ends Q)) ≤ t.termExponent ∧
      ∀ Γ : ℕ, Γ = powerPrice P.γ n ∨ Γ = fourthPrice n →
        2 ≤ Γ ∧ Γ ≤ M ∧
        (F.Sat → G.Value Γ G.tree.card) ∧
        (¬F.Sat → G.Value Γ (Γ * G.tree.card)) ∧
        (∀ D, G.Solution D → revised G.tree Γ D < Γ * G.tree.card →
          ∃ w ∈ Q.inspect (ordinaryArcs ((layout R).plan.collapse
            ((layout R).plan.multiplier M) D)), F.Satisfies (F.recover w)) := by
  filter_upwards [P.admissible,threshold_window P] with s v hw
  refine ⟨v,fun F => ?_⟩
  let t := v.pair
  let M := 2^(t.u/2)
  let Q := t.data.reduction F t.h
  obtain ⟨hm,hd,hwindow⟩ := hw v
  obtain ⟨R,hread,hgap⟩ := t.data.reoptimization F t.h t.input (Γₘ:=M) hm hd
  let n := Fintype.card ((layout R).Network M)
  let G := (Reopt.Exact.laws R).instanceAt M
  have hlow : 4*s ≤ Fintype.card (Ends Q) := by
    rw [Reopt.Exact.terminals]
    exact t.data.lower.trans ((Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (t.data.alphabet_pos t.input) _)))
  have hn : 4*s ≤ n := hlow.trans (Fintype.card_le_of_embedding G.graph.term)
  have hM : M ≤ 2^t.u := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  obtain ⟨_,_,ht,hk⟩ := t.data.certified_volume F t.h t.size R hM
  obtain ⟨hp,hp',hf,hf'⟩ := hwindow n hn ht
  refine ⟨R,hread,hn,ht,hk,?_⟩
  intro Γ hΓ
  have hg : 2 ≤ Γ ∧ Γ ≤ M := by
    rcases hΓ with rfl|rfl
    · exact ⟨hp,hp'⟩
    · exact ⟨hf,hf'⟩
  exact ⟨hg.1,hg.2,hgap Γ hg.1 hg.2⟩

end DirectedSteiner.Tradeoff.Target
