import DirectedSteiner.Lower.Hard

/-! Binary equations testing all shared variables of the blocks.
The stage choices are the original local tuples. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {I : Type} [Fintype I] {p d s L : ℕ} (S : Blocks I p d)

theorem consistency (hp : 0 < p) (hs : p * Fintype.card I * L ≤ s) :
    ∃ X : ∀ i, S.Tuple (2^L) i → Fin s → ZMod 2,
      ∀ v : History (S.Tuple (2^L)),
        (∑ i, X i (v i)) = 0 ↔ ∃ x : I → Fin (2^L), v = S.history x := by
  let bit : Fin (2^L) ≃ (Fin L → ZMod 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin])
  have hcard : Fintype.card (Fin p × I × Fin L) ≤ Fintype.card (Fin s) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, ← mul_assoc] using hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have href : ∀ u : I, ∃ i : Fin p, (∃ j, u ∈ S.vars j) → u ∈ S.vars i := by
    intro u
    by_cases h : ∃ j, u ∈ S.vars j
    · obtain ⟨i,hi⟩ := h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0,hp⟩, fun h' => (h h').elim⟩
  choose r hr using href
  let val (i : Fin p) (t : S.Tuple (2^L) i) (u : I) : Fin (2^L) :=
    if h : u ∈ S.vars i then t ⟨u,h⟩ else 0
  let Y (i : Fin p) (t : S.Tuple (2^L) i) (a : Fin p × I × Fin L) : ZMod 2 :=
    if a.2.1 ∈ S.vars a.1 then
      (if a.1 = i then bit (val i t a.2.1) a.2.2 else 0) -
      (if r a.2.1 = i then bit (val i t a.2.1) a.2.2 else 0)
    else 0
  let X (i : Fin p) (t : S.Tuple (2^L) i) := Function.extend e (Y i t) 0
  have test (v : History (S.Tuple (2^L))) (j : Fin p) (u : I) (k : Fin L) :
      (∑ i, X i (v i)) (e (j,u,k)) =
      if u ∈ S.vars j then bit (val j (v j) u) k - bit (val (r u) (v (r u)) u) k else 0 := by
    rw [Finset.sum_apply]
    simp only [X, e.injective.extend_apply]
    by_cases h : u ∈ S.vars j <;> simp [Y,h,sum_sub_distrib]
  refine ⟨X, fun v => ⟨?_,?_⟩⟩
  · intro h
    refine ⟨fun u => val (r u) (v (r u)) u, ?_⟩
    funext j u
    have hv : val j (v j) u.val = val (r u.val) (v (r u.val)) u.val := by
      apply bit.injective
      funext k
      apply sub_eq_zero.mp
      simpa only [h, Pi.zero_apply, ite_eq_left u.property] using (test v j u.val k).symm
    simpa only [history,val,dite_eq_left u.property] using hv
  · rintro ⟨x,rfl⟩
    funext b
    by_cases h : ∃ a, e a = b
    · obtain ⟨⟨j,u,k⟩,rfl⟩ := h
      rw [test, Pi.zero_apply]
      by_cases hu : u ∈ S.vars j
      · simp [hu,val,hr u ⟨j,hu⟩,history]
      · exact ite_eq_right hu
    · rw [Finset.sum_apply, Pi.zero_apply]
      exact sum_eq_zero fun i _ => Function.extend_apply' (f := ⇑e) (Y i (S.history x i)) (0 : Fin s → ZMod 2) b h

end DirectedSteiner.Lower.Blocks
