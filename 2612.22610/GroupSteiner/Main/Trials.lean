import GroupSteiner.Main.Preprocess
import GroupSteiner.Main.Loop
import GroupSteiner.CompressedTour.Materialize

/-! Combine the two propositions at a fixed budget. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network
open Search

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] [DecidableEq G]
    (N : Network V E G) (j : ℕ)

def divisor := 4*N.layout.P.L

def rounds := N.divisor * (Nat.log 2 (Fintype.card G)+1)

omit [Fintype G] [DecidableEq G] [Fintype E] in
theorem divisor_pos : 0 < N.divisor := Nat.mul_pos (by decide) N.layout.P.L_pos

omit [Fintype G] [DecidableEq G] [Fintype V] in
theorem budget_real : (0:ℝ) < N.budget j := by exact_mod_cast N.budget_pos j

def reward (a : Finset G) := (search (N.recursive (N.budget_real j)) a).report

def charged (a : Finset G) := N.output (N.budget_real j) a

def trial := Greedy.run N.divisor (N.reward j) (N.charged j) N.rounds N.pending

theorem reward_ok (a : Finset G) :
    N.Covers (N.charged j a) (N.reward j a) ∧ N.bill (N.charged j a) ≤ 1024*N.budget j := by
  obtain ⟨_,hb,hc⟩ := N.output_spec (N.budget_real j) a
  exact ⟨hc,by unfold charged; exact_mod_cast hb⟩

theorem sufficient {S : Finset E} (hf : N.Feasible S) (hb : N.bill S ≤ N.budget j)
    (a : Finset G) : N.reward j a ⊆ a ∧ a.card ≤ N.divisor*(N.reward j a).card := by
  have hp := N.budget_real j
  obtain ⟨b,hr,hs,hc⟩ := (prop_metric N hp).2.2 S hf (by exact_mod_cast hb) a
  have he := prop_solver (N.recursive hp) a
  refine ⟨he.2.1,hc.trans ?_⟩
  have ht := Nat.mul_le_mul_left 2 (he.2.2.1 b hr hs)
  apply ht.trans_eq
  change 2*(2*N.layout.P.L*(N.reward j a).card) = 4*N.layout.P.L*(N.reward j a).card
  ring

theorem trial_cost : (N.trial j).calls ≤ N.rounds := Greedy.count ..

theorem trial_sound {T : Finset E} (h : (N.trial j).answer = some T) :
    N.Covers T N.pending ∧ N.bill T ≤ N.rounds * (1024*N.budget j) :=
  Greedy.sound (N.reward_ok j) _ _ _ h

theorem trial_accept {S : Finset E} (hf : N.Feasible S) (hb : N.bill S ≤ N.budget j) :
    ∃ T, (N.trial j).answer = some T :=
  Greedy.succeeds N.divisor_pos (N.sufficient j hf hb) (N.charged j)
    (Greedy.start N.divisor_pos (card_le_univ N.pending))

def candidate := (N.trial j).answer.map fun T => N.span (N.free ∪ T)

theorem candidate_spec {S : Finset E} (h : N.candidate j = some S) :
    N.Feasible S ∧ N.bill S ≤ N.rounds * (1024*N.budget j) := by
  obtain ⟨T,ht,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hc,hm⟩ := N.trial_sound j ht
  obtain ⟨hf,hb⟩ := N.finish_tree hc
  exact ⟨hf,hb.trans hm⟩

end GroupSteiner.Network
