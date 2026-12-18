import DirectedSteiner.Lower.PathLinear
import DirectedSteiner.Lower.PathCodec
import DirectedSteiner.Lower.PathDimension
import DirectedSteiner.Lower.PathRepresentatives
import DirectedSteiner.Lower.AllocationRound
import DirectedSteiner.Lower.BoundedCosts

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

theorem path_lp (ht : 0 < Fintype.card T) (hh : 0 < G.height) (hs : G.Spans G.arcs) :
    Fintype.card (PathIndex X G.height) ≤ (Fintype.card X)^(G.height+5) ∧
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      ∃ (L : PathVec X G.height →ₗ[ℝ] E) (b : E) (Y : Arcs X → PathVec X G.height),
        (∀ z, L z = b ↔ equations G z 1) ∧
        ∀ c : Cost X, ∃ f : PathVec X G.height →ₗ[ℝ] ℝ,
        (∀ A, G.Tree A → G.Spans A → 0 ≤ Y A ∧ L (Y A) = b ∧ f (Y A) = c.bill A) ∧
        ∀ z, 0 ≤ z → L z = b →
          G.Valid (recover G (unpack G z) c) ∧ G.Spans (recover G (unpack G z) c) ∧
          c.bill (recover G (unpack G z) c) ≤ layerRatio G * f z := by
  obtain ⟨E,a,m,L,b,hL⟩ := path_slice G
  let _ := a
  let _ := m
  have col (A : Arcs X) : ∃ z : PathVec X G.height, G.Tree A → G.Spans A →
      0 ≤ z ∧ L z = b ∧ ∀ e, z (.inl e) = incidence A e := by
    by_cases h : G.Tree A ∧ G.Spans A
    · obtain ⟨u,hu,hw,hc⟩ := tree_paths ht hh A h.1 h.2
      have hi : 0 ≤ incidence A := fun e => by
        change 0 ≤ (if e ∈ A then (1:ℝ) else 0)
        split <;> simp
      obtain ⟨hp,he⟩ := path_encode hu hw _ hi hc
      exact ⟨_,fun _ _ => ⟨hp,(hL _).2 he,fun _ => rfl⟩⟩
    exact ⟨0,fun ha hs' => (h ⟨ha,hs'⟩).elim⟩
  choose Y hY using col
  refine ⟨(path_dimension ht hh hs).2,E,a,m,L,b,Y,hL,fun c => ?_⟩
  let f : PathVec X G.height →ₗ[ℝ] ℝ := ∑ e ∈ G.arcs, c.val e • LinearMap.proj (.inl e)
  have hf (z) : f z = ∑ e ∈ G.arcs, c.val e * z (.inl e) := by
    simp [f,LinearMap.sum_apply]
  refine ⟨f,?_,?_⟩
  · intro A ha hv
    obtain ⟨hp,hb,he⟩ := hY A ha hv
    refine ⟨hp,hb,?_⟩
    have sub : A ⊆ G.arcs := G.valid_iff.mp ha.1
    rw [hf,Cost.bill]
    calc
      _ = ∑ e ∈ G.arcs, if e ∈ A then c.val e else 0 := by
        exact sum_congr rfl fun e _ => by simp [he,incidence]
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  · intro z hz he
    obtain ⟨hu,hw,hc⟩ := path_decode hz ((hL z).1 he)
    obtain ⟨hv,hr,hb⟩ := path_round hh hs hu hw c
    refine ⟨hv,hr,hb.trans (mul_le_mul_of_nonneg_left ?_ (by unfold layerRatio; positivity))⟩
    rw [path_cost_identity hw,hf]
    exact sum_le_sum fun e hen => mul_le_mul_of_nonneg_left (hc e hen) (c.pos e)

theorem path_bounded (ht : 0 < Fintype.card T) (hh : 0 < G.height) (hs : G.Spans G.arcs) :
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      ∀ M, BoundedLinearFormulation G M (layerRatio G) (PathIndex X G.height) E := by
  obtain ⟨_,E,a,m,L,b,Y,_,h⟩ := path_lp ht hh hs
  let _ := a
  let _ := m
  refine ⟨E,a,m,fun M => ⟨L,b,Y,fun w hw => ?_⟩⟩
  let c : Cost X := ⟨w,by
    intro e
    obtain ⟨j,_,he⟩ := hw e
    rw [he]
    positivity⟩
  obtain ⟨f,hY,hZ⟩ := h c
  refine ⟨f,0,?_,?_⟩
  · intro A ha hv _
    rw [add_zero]
    exact hY A ha hv
  · intro z hz he q hq
    obtain ⟨hv,hr,hb⟩ := hZ z hz he
    rw [add_zero]
    exact (hq _ hv hr).trans hb

end DirectedSteiner.Lower.Flow
