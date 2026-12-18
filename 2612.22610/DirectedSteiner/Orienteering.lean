import DirectedSteiner.Partial

/-! Appendix D. A single unit-prize orienteering call followed by
inspection. The budget is capped by the vertex count minus one. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner

theorem Layered.tree_size {X T : Type} [Fintype X] {G : Layered X T}
    {A : Finset (X × X)} (ht : G.Tree A) : A.card ≤ Fintype.card X - 1 := by
  have hi : Set.InjOn Prod.snd (A : Set (X × X)) := by
    rintro ⟨u,x⟩ hu ⟨v,y⟩ hv (rfl : x = y)
    exact Prod.ext (ht.2.1 hu hv) rfl
  have hs : A.image Prod.snd ⊆ univ.erase G.root := by
    intro x hx
    obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro hv
    have hh := G.up (ht.1 he)
    rw [show v = G.root from hv, G.start] at hh
    omega
  simpa only [card_image_of_injOn hi,card_erase_of_mem (mem_univ _),card_univ] using
    card_le_card hs

namespace Protocol
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
    [Fintype W] [Fintype C] [Nonempty C] [Fintype Z] [∀ i, Fintype (V i)]
    {P : Protocol V Z W C B} {η₀ η₁ α β : ℝ}

theorem orienteering_gap (H : P.Laws η₀ η₁) (ha : 1 ≤ α) (hb : 1 ≤ β)
    (hg : α * β * ((h:ℝ)+1) * threshold h W C η₀ η₁ < 1)
    {D : Finset P.UnitEdge} (ok : P.unitGraph.Valid D)
    (hc : (D.card:ℝ) ≤ α * (min P.budget (Fintype.card P.UnitNode - 1) : ℕ))
    (hr : ∀ A, P.unitGraph.Tree A → A.card ≤ min P.budget (Fintype.card P.UnitNode - 1) →
      P.unitGraph.fraction A ≤ β * P.unitGraph.fraction D) :
    (P.inspect (P.denormalize D)).Nonempty ↔ ∃ v, P.witness v := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(verified hv).1⟩
  · rintro ⟨v,hv⟩
    obtain ⟨A,ht,hs,hcA⟩ := unit_complete H hv
    have hrA := hr A ht (le_min hcA (Layered.tree_size ht))
    have : Nonempty (Terminal h W C) := Fintype.card_pos_iff.mp H.terminals
    rw [P.unitGraph.full hs] at hrA
    have hd := hc.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left _ _)) (zero_le_one.trans ha))
    have ht₀ := H.threshold_pos
    have hp : 0 < (P.budget:ℝ) := Nat.cast_pos.mpr (budget_pos H)
    apply partial_recovery H ok
    apply (lt_div_iff₀ (by positivity)).mpr
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans hb)
    calc
      _ ≤ β * (α * P.budget * (((h:ℝ)+1) * threshold h W C η₀ η₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
          (zero_le_one.trans hb)
      _ = (α * β * ((h:ℝ)+1) * threshold h W C η₀ η₁) * P.budget := by ring
      _ < P.budget := mul_lt_of_lt_one_left hp hg
      _ ≤ (β * P.unitGraph.fraction D) * P.budget := le_mul_of_one_le_left hp.le hrA
      _ = _ := mul_assoc _ _ _

end Protocol
end DirectedSteiner
