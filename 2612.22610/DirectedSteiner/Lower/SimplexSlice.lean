import DirectedSteiner.Lower.ArcModel
import DirectedSteiner.Models.TwoCosts

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models.Simplex
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

theorem simplex_upper {X T : Type} [Fintype X] (G : Layered X T) {m d : ℕ} {Γ : ℝ}
    (hmin : (∃ A, G.Tree A ∧ G.Spans A ∧ A.card = m) ∧
      ∀ A, G.Tree A → G.Spans A → m ≤ A.card)
    (hd : 1 ≤ d) (hm : d ≤ m) (hΓ : 1 ≤ Γ) :
    ∃ (I : Type) (fi : Fintype I),
      letI : Fintype I := fi
      Fintype.card I ≤ (Fintype.card X)^(2*d+1) ∧
      HasLinearFormulation G Γ (ratio Γ m d) I ℝ := by
  obtain ⟨hsize,hrep,hsound,_,_⟩ := two_costs G hmin hd hm hΓ
  let J := pairs (trees G) d
  let L : (↥J → ℝ) →ₗ[ℝ] ℝ := ∑ j : ↥J, LinearMap.proj j
  let Y := fun A : Finset (X × X) => fun j : ↥J => represent d A j.val
  have hL (z : Pair (X × X) → ℝ) :
      L (fun j : ↥J => z j.val) = ∑ j ∈ J, z j := by
    unfold L
    rw [LinearMap.sum_apply]
    exact sum_coe_sort J z
  refine ⟨↥J,inferInstance,?_,L,1,Y,?_⟩
  · rw [Fintype.card_coe]
    exact hsize
  intro w hw
  let f : (↥J → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j : ↥J, (LinearMap.proj j : (↥J → ℝ) →ₗ[ℝ] ℝ).smulRight (vertex d w j.val)
  have hf (z : Pair (X × X) → ℝ) :
      f (fun j : ↥J => z j.val) = objective (trees G) d w z := by
    unfold f
    rw [LinearMap.sum_apply]
    exact sum_coe_sort J (fun j => z j * vertex d w j)
  refine ⟨f,0,?_,?_⟩
  · intro A ht hs _
    obtain ⟨⟨hn,he⟩,hcost⟩ := hrep A ht hs
    refine ⟨fun j => hn j.val j.property,(hL (represent d A)).trans he,?_⟩
    rw [add_zero]
    exact (hf (represent d A)).trans (hcost w)
  · intro Z hz he q hq
    let z := fun j : Pair (X × X) => if h : j ∈ J then Z ⟨j,h⟩ else 0
    have heq : (fun j : ↥J => z j.val) = Z := by
      funext j
      exact dite_eq_left j.property
    have hfeas : feasible (trees G) d z := by
      constructor
      · intro j hj
        unfold z
        rw [dite_eq_left (show j ∈ J from hj)]
        exact hz ⟨j,hj⟩
      · change (∑ j ∈ J, z j) = 1
        rw [← hL,heq,he]
    have hb : Bounded w Γ := by
      intro e
      rcases hw e with h|h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
    rw [add_zero, ← heq, hf]
    exact hsound w hb q hq z hfeas

end DirectedSteiner.Lower
