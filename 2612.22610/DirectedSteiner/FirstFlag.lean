import DirectedSteiner.MasterCounting

/-! Earliest local flags and the two ways of bounding the mass of
distinct public-map prefixes. The bound by response count can be loose. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner

variable {h : ℕ}

def earliest (p : Fin h → Prop) :=
  let D := univ.filter p
  if e : D.Nonempty then some (D.min' e) else none

theorem no_flag {p : Fin h → Prop} : earliest p = none ↔ ∀ i, ¬p i := by
  unfold earliest
  dsimp only
  split
  · rename_i e
    obtain ⟨i,hi⟩ := e
    exact iff_of_false (by simp) fun he => he i (mem_filter.mp hi).2
  · rename_i e
    exact iff_of_true rfl fun i hi => e ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem first_flag {p : Fin h → Prop} {i : Fin h} :
    earliest p = some i ↔ p i ∧ ∀ j < i, ¬p j := by
  unfold earliest
  dsimp only
  split
  · rename_i e
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(mem_filter.mp (min'_mem _ e)).2,?_⟩
      intro j hj hp
      exact hj.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,hp⟩))
    · rintro ⟨hi,hj⟩
      exact le_antisymm (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,hi⟩))
        (le_of_not_gt fun hl => hj _ hl (mem_filter.mp (min'_mem _ e)).2)
  · rename_i e
    exact iff_of_false (by simp) fun he => e ⟨i,mem_filter.mpr ⟨mem_univ _,he.1⟩⟩

namespace Protocol
variable {V : Fin h → Type} {Z W C B : Type} (P : Protocol V Z W C B)
    (v : History V) (c : C) (i : Fin h)

theorem mass_bound {u : ℝ} (hu : ∀ b ∈ P.bad v c i,
    (((P.codes i (v i)).image (P.read c b i)).card:ℝ) ≤ u) :
    P.mass v c i ≤ (P.keys v c i).card * u := by
  rw [← nsmul_eq_mul,← sum_const,mass]
  apply sum_le_sum
  intro p hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
  exact hu b hb

theorem by_responses {u : ℝ} (h : 0 ≤ u) (hu : ∀ b ∈ P.bad v c i,
    (((P.codes i (v i)).image (P.read c b i)).card:ℝ) ≤ u) :
    P.mass v c i ≤ (P.answers c).card * u :=
  (P.mass_bound v c i hu).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_image_le.trans (card_filter_le _ _))) h)

/-- A smaller index suffices when it determines all the maps up to
and including the first flag. This is used for curve restrictions. -/
theorem key_count {Y : Type} (f : B → Y) (D : Finset Y)
    (hD : ∀ b ∈ P.bad v c i, f b ∈ D)
    (he : ∀ b ∈ P.bad v c i, ∀ a ∈ P.bad v c i, f b = f a → P.key c i b = P.key c i a) :
    (P.keys v c i).card ≤ D.card := by
  have hh : ∀ p ∈ P.keys v c i, ∃ b ∈ P.bad v c i, P.key c i b = p :=
    fun _ h => mem_image.mp h
  let g (p : P.keys v c i) : D :=
    ⟨f (hh _ p.property).choose,hD _ (hh _ p.property).choose_spec.1⟩
  have hg : Function.Injective g := by
    intro p a hp
    apply Subtype.ext
    exact (hh _ p.property).choose_spec.2.symm.trans
      ((he _ (hh _ p.property).choose_spec.1 _ (hh _ a.property).choose_spec.1
        (congrArg Subtype.val hp)).trans (hh _ a.property).choose_spec.2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

end Protocol
end DirectedSteiner
