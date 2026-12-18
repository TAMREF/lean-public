import DirectedSteiner.Rounding.Distances
import DirectedSteiner.Rounding.Prune

/-! A potential form of flow conservation. Unit paths give 0–1 flows,
and every feasible nonnegative flow pays its value times the distance. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


abbrev Vector (V : Type) := V × V → ℝ

variable {V : Type}

def incidence (S : Arcs V) (e : V × V) : ℝ := if e ∈ S then 1 else 0

namespace Net

def shift (f : V → ℝ) (e : V × V) := f e.2 - f e.1

def changeAt (G : Net V) (y : Vector V) (f : V → ℝ) :=
  ∑ e ∈ G.arcs, y e * shift f e

structure Flow (G : Net V) (u v : V) (z : ℝ) (y : Vector V) : Prop where
  pos : ∀ e ∈ G.arcs, 0 ≤ y e
  balance : ∀ f : V → ℝ, G.changeAt y f = z*(f v - f u)

variable {G : Net V} {u v : V} {z : ℝ} {y : Vector V}

theorem zero_flow (G : Net V) (u v : V) : G.Flow u v 0 0 :=
  ⟨fun _ _ => le_rfl,fun _ => by simp [changeAt]⟩

theorem Flow.cost (hy : G.Flow u v z y) (c : Cost V) :
    z * G.dist c u v ≤ c.value y G.arcs := by
  have h := hy.balance (G.dist c u)
  rw [G.self,sub_zero] at h
  rw [← h]
  apply sum_le_sum
  intro e he
  rw [mul_comm (c.val e)]
  exact mul_le_mul_of_nonneg_left (G.step c u e he) (hy.pos e he)

theorem Flow.reachable (hy : G.Flow u v z y) (hz : 0 < z) : Reach u G.arcs v := by
  by_contra hr
  let f (w : V) : ℝ := if Reach u G.arcs w then 0 else 1
  have hb := hy.balance f
  have he : G.changeAt y f ≤ 0 := by
    apply sum_nonpos
    intro e he
    apply mul_nonpos_of_nonneg_of_nonpos (hy.pos _ he)
    rw [shift,sub_nonpos]
    by_cases ha : Reach u G.arcs e.1
    · simp only [f,ite_eq_left ha,ite_eq_left (ha.step he),le_refl]
    · simp only [f,ite_eq_right ha]; split <;> norm_num
  rw [hb,show f v = 1 by exact ite_eq_right hr,show f u = 0 by exact ite_eq_left Reach.root,
    sub_zero,mul_one] at he
  exact hz.not_ge he

theorem Grow.path {r : V} {U : Finset V} {A : Arcs V} (h : Grow r U A) :
    ∀ t ∈ U, ∃ S ⊆ A, ∀ f : V → ℝ, ∑ e ∈ S, shift f e = f t - f r := by
  induction h with
  | root =>
    intro t ht
    have := mem_singleton.mp ht
    exact ⟨∅,empty_subset _,fun _ => by simp [this]⟩
  | @add U A a b h ha hb ih =>
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · obtain ⟨S,hs,hf⟩ := ih _ ha
      refine ⟨insert (a,t) S,insert_subset (mem_insert_self ..)
        (hs.trans (subset_insert ..)),fun f => ?_⟩
      have he : (a,t) ∉ S := fun he => hb (h.ends _ (hs he)).2
      rw [sum_insert he,hf,shift]
      dsimp; ring
    · obtain ⟨S,hs,hf⟩ := ih _ ht
      exact ⟨S,hs.trans (subset_insert ..),hf⟩

theorem unit_flow [Fintype V] {A : Arcs V} (hs : A ⊆ G.arcs) (h : Reach u A v) :
    ∃ y, G.Flow u v 1 y ∧ ∀ e, y e ≤ incidence A e := by
  let G' : Net V := ⟨u,∅,G.arcs⟩
  obtain ⟨hp,W,hw,hr⟩ := G'.prune_spec A
  obtain ⟨S,hS,hf⟩ := hw.path _ (hr v h)
  have hh := hS.trans hp
  have ha := hh.trans hs
  refine ⟨incidence S,⟨fun e _ => by unfold incidence; split <;> norm_num,?_⟩,?_⟩
  · intro f
    have hex : G.arcs.filter (fun e => e ∈ S) = S := filter_mem_eq_inter.trans
      (inter_eq_right.mpr ha)
    rw [changeAt,one_mul]
    simp only [incidence,ite_mul,one_mul,zero_mul,← sum_filter,hex]
    exact hf f
  · intro e
    by_cases he : e ∈ S
    · simp [incidence,he,hh he]
    · simp only [incidence,ite_eq_right he]; split <;> norm_num

end Net
end DirectedSteiner.Rounding
