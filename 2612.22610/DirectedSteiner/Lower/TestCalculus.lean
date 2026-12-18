import DirectedSteiner.Lower.TestRows

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

variable {m n : ℕ} {P Q : (I → ℝ) → Prop}

theorem Tests.imp (h : Tests m P) (hn : m ≤ n)
    (f : ∀ w, (∑ i, w i) = 1 → P w → Q w) : Tests n Q := by
  obtain ⟨R,hr,hp,hq⟩ := h
  exact ⟨R,hr.trans hn,hp,fun w hw hw' => f w hw (hq w hw hw')⟩

theorem Tests.both (h : Tests m P) (g : Tests n Q) :
    Tests (m+n) (fun w => P w ∧ Q w) := by
  obtain ⟨R,hr,hp,hq⟩ := h
  obtain ⟨S,hs,ht,hu⟩ := g
  refine ⟨R ∪ S,(card_union_le _ _).trans (Nat.add_le_add hr hs),?_,?_⟩
  · intro f hf
    exact (mem_union.mp hf).elim (hp f) (ht f)
  · intro w hw hpos
    exact ⟨hq w hw (fun f hf => hpos f (mem_union_left _ hf)),
      hu w hw (fun f hf => hpos f (mem_union_right _ hf))⟩

theorem Tests.all {J : Type} (D : Finset J) (P : J → (I → ℝ) → Prop)
    (h : ∀ j ∈ D, Tests n (P j)) :
    Tests (D.card*n) (fun w => ∀ j ∈ D, P j w) := by
  have hall (j : J) : Tests n (fun w => j ∈ D → P j w) := by
    by_cases hj : j ∈ D
    · exact (h j hj).imp le_rfl (fun _ _ hp _ => hp)
    · exact ⟨∅,by simp,by simp,fun _ _ _ hmem => (hj hmem).elim⟩
  unfold Tests at hall
  choose R hsize hpos hforce using hall
  refine ⟨D.biUnion R,card_biUnion_le_card_mul _ _ _ (fun j _ => hsize j),?_,?_⟩
  · intro f hf
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
    exact hpos j f hj
  · intro w hw hmix j hj
    exact hforce j w hw (fun f hf => hmix f (mem_biUnion.mpr ⟨j,hj,hf⟩)) hj

theorem Tests.zero (f : ∀ w, (∑ i, w i) = 1 → P w) : Tests 0 P := by
  exact ⟨∅,by simp,by simp,fun w hw _ => f w hw⟩

theorem Tests.pos (f : I → ℝ) (h : ∀ i, 0 ≤ f i) : Tests 1 (fun w => 0 ≤ mix w f) := by
  exact ⟨{f},by simp,by simpa using h,fun _ _ hp => hp f (mem_singleton_self _)⟩

theorem Tests.le (f g : I → ℝ) (h : ∀ i, f i ≤ g i) : Tests 1 (fun w => mix w f ≤ mix w g) := by
  refine (Tests.pos (fun i => g i - f i) (fun i => sub_nonneg.mpr (h i))).imp le_rfl ?_
  intro w _ hw
  simpa only [mix,mul_sub,sum_sub_distrib,sub_nonneg] using hw

theorem mix_const (w : I → ℝ) (hw : (∑ i, w i) = 1) (x : ℝ) :
    mix w (fun _ => x) = x := by
  rw [mix,← sum_mul,hw,one_mul]

theorem Tests.flow {u v : V} {y : I → Vector V} {z : I → ℝ}
    (h : ∀ i, G.Flow u v (z i) (y i)) :
    Tests (Fintype.card V ^ 2) (fun w => G.Flow u v (mix w z) (blend w y)) := by
  have hp := Tests.all G.arcs (fun e w => 0 ≤ blend w y e)
    (fun e he => Tests.pos (fun i => y i e) (fun i => (h i).pos e he))
  refine hp.imp ?_ ?_
  · rw [mul_one,sq,← Fintype.card_prod]
    exact card_le_univ _
  · intro w _ hw
    refine ⟨hw,fun f => ?_⟩
    simp only [Net.changeAt,blend,mix,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← (h i).balance]
    simp only [Net.changeAt,mul_sum,mul_assoc]

end DirectedSteiner.Rounding.FiniteLP
