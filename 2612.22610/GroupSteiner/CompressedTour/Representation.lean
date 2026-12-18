import GroupSteiner.CompressedTour.Certificate

/-! Undo the change of length units. The construction takes a space, an
incidence function, a root and a budget. It does not take a comparison walk. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} {X : Space V} {C : Layout} {B : ℝ} {u v : V}

def Space.scaled (X : Space V) (c : ℝ) (hc : 0 < c) : Space V where
  dist u v := c*X.dist u v
  nonneg u v := mul_nonneg hc.le (X.nonneg u v)
  self u := by rw [X.self,mul_zero]
  symm u v := by rw [X.symm]
  tri u v w := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (X.tri u v w) hc.le
  sep := by
    intro u v h
    apply X.sep
    exact nonpos_of_mul_nonpos_right h hc

theorem Route.scaled_cost (z : Route V u v) (X : Space V) (c : ℝ) (hc : 0 < c) :
    z.cost (X.scaled c hc) = c * z.cost X := by
  induction z with
  | link => rfl
  | join _ _ ih ik => rw [cost,cost,ih,ik,mul_add]

def factor (C : Layout) (B : ℝ) := (C.M:ℝ)/(32*B)

theorem factor_pos (C : Layout) (hB : 0 < B) : 0 < factor C B :=
  div_pos (by exact_mod_cast C.M_pos) (by positivity)

variable [Fintype V] [DecidableEq G]

def represent (X : Space V) (C : Layout) (f : V → Finset G) (r : V) (hB : 0 < B) :=
  problem (X.scaled (factor C B) (factor_pos C hB)) C f r

theorem representation (X : Space V) (C : Layout) (f : V → Finset G) (r : V)
    (hn : Fintype.card V ≤ C.n) (hB : 0 < B) :
    let d := represent X C f r hB
    (∀ a, d.family.can a → Realizes X f r r (1024*B) (2*C.M) a) ∧
    (∀ a, Realizes X f r r (2*B) (2*C.n+1) a →
      ∃ b, d.family.can b ∧ b ⊆ a ∧ a.card ≤ 2*b.card) := by
  let c := factor C B
  have hc : 0 < c := factor_pos C hB
  let Y := X.scaled c hc
  let d := represent X C f r hB
  constructor
  · intro a ha
    obtain ⟨z,hz,hm,hf⟩ := sound (X:=Y) (C:=C) (r:=r) (f:=f) ha
    refine ⟨z,?_,hm,hf⟩
    apply le_of_mul_le_mul_left _ hc
    rw [← z.scaled_cost X c hc]
    apply hz.trans_eq
    unfold c factor
    field_simp
    ring
  · intro a ha
    by_cases he : a.Nonempty
    · obtain ⟨z,hz,hm,hf⟩ := ha
      have hl : z.cost Y ≤ (C.M:ℝ)/16 := by
        rw [show Y = X.scaled c hc from rfl,z.scaled_cost]
        apply (mul_le_mul_of_nonneg_left hz hc.le).trans_eq
        unfold c factor
        field_simp
        ring
      have hn' : 0 < C.n := (card_pos.mpr (show (univ : Finset V).Nonempty from
        ⟨r,mem_univ _⟩)).trans_le (card_univ.trans_le hn)
      obtain ⟨y,H,service⟩ := schedule hn' z hl hm hf he
      obtain ⟨t,_,half'⟩ := half H hn service
      exact ⟨_,d.family.down (realizes_good f H t) inter_subset_right,inter_subset_left,half'⟩
    · exact ⟨∅,d.empty,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp he]⟩

end GroupSteiner.Tour
