import DirectedSteiner.Lower.Shared

/-! The expanded graph contains at least as many vertices as symbols.
Positive violation count forces some stage to read a variable. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models

variable {I : Type} [Fintype I] {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C]
    {P : Protocol (S.Tuple N) Z F C B} {α β : ℝ}

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768

theorem alphabet_lower (H : P.Laws α β) (hc : ∀ x, 0 < S.count x) :
    N ≤ Fintype.card P.UnitNode := by
  rcases Nat.eq_zero_or_pos N with hN|hN
  · exact hN.trans_le (Nat.zero_le _)
  obtain ⟨i,hi⟩ := card_pos.mp (hc 0)
  have hv : (S.vars i).Nonempty := by
    by_contra hn
    have hbad (x) : S.bad i x :=
      S.localBad i 0 x (fun j hj => (hn ⟨j,hj⟩).elim) (mem_filter.mp hi).2
    have hm := S.zero i
    simp only [mass,ind,hbad,ite_true,mul_one,S.density.norm] at hm
    exact (Nat.cast_pos.mpr (Fintype.card_pos (α:=Bits I)) : (0:ℝ) < _).ne' hm
  obtain ⟨j,hj⟩ := hv
  have hp : 0 < (P.codes i (fun _ => ⟨0,hN⟩)).card := by
    rw [H.size]
    exact H.pos
  obtain ⟨z,_⟩ := card_pos.mp hp
  let f : Fin N → P.UnitNode := fun a =>
    Ports.stop P.graph (Protocol.decideAt ⟨i,(fun _ => z),fun _ => a⟩) 0
  apply (Fintype.card_fin N).ge.trans
  apply Fintype.card_le_of_injective f
  intro a b he
  have hd := Sum.inl.inj (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj he)).1)
  have ht := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hd).2)).2
  exact congrFun ht ⟨j,hj⟩

end DirectedSteiner.Lower.Blocks
