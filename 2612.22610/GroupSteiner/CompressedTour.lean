import GroupSteiner.CompressedTour.Lift
import GroupSteiner.CompressedTour.Double

/-! Proposition 3.1 for a finite undirected network. The root component
and its zero-price classes are computed, and the original vertex count
determines the search parameters. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Search Tour

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] [DecidableEq G]
    (N : Network V E G)

omit [Fintype E] [Fintype G] [DecidableEq G] in
include N in
theorem Network.size_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨N.root⟩

def Network.layout := Layout.make (Fintype.card V) N.size_pos

def Network.recursive {B : ℝ} (hB : 0 < B) :=
  represent N.metric N.layout N.serve N.origin hB

theorem prop_metric {B : ℝ} (hB : 0 < B) :
    let p := N.recursive hB
    (∀ a, p.family.can a →
      Realizes N.metric N.serve N.origin N.origin (1024*B) (2*N.layout.M) a) ∧
    (∀ a, p.family.can a → ∃ S, N.Covers S a ∧ (N.bill S:ℝ) ≤ 1024*B) ∧
    (∀ S, N.Feasible S → (N.bill S:ℝ) ≤ B → ∀ active,
      ∃ a, p.family.can a ∧ a ⊆ active ∧ active.card ≤ 2*a.card) := by
  obtain ⟨hs,hc⟩ := representation N.metric N.layout N.serve N.origin N.core_size hB
  exact ⟨hs,fun a ha => N.lift (hs a ha),fun _ hf hb _ => hc _ (Network.comparison hf hb)⟩

omit [Fintype E] [Fintype G] [DecidableEq G] in
theorem graph_generation {X : Space V} {C : Layout} {d h : ℕ}
    (g : Gap X C d) (u : V) (hp : C.P.p ≤ h) (hs : h ≤ C.P.S) :
    2*(g.vertices u h).card^2 ≤ 2^(32*h) ∧ 2^(32*h) ≤ (2^C.P.b)^scaleDegree := by
  refine ⟨C.double_square hp (g.vertex_count u h hp),?_⟩
  rw [← pow_mul,show C.P.b*scaleDegree = 32*C.P.S by unfold Params.S scaleDegree; ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)

end GroupSteiner
