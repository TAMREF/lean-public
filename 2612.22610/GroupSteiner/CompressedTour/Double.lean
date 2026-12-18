import GroupSteiner.CompressedTour.Metric

/-! A doubled tree traversal, expressed by inserting an out-and-back link
at a previous visit. Retaining the idle link also covers the singleton tree. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Tour

namespace Tour.Route
variable {V G : Type} {u v a b : V}

def visits (a : V) : {u v : V} → Route V u v → Prop
  | _, _, .link u _ => a = u
  | _, _, .join p q => visits a p ∨ visits a q

theorem reports [DecidableEq G] (f : V → Finset G) (z : Route V u v)
    (h : z.visits a) : f a ⊆ z.report f := by
  induction z with
  | link u v =>
    change a = u at h
    subst a
    exact Subset.rfl
  | join p q ih ik =>
    rw [visits] at h
    exact h.elim (fun h => (ih h).trans subset_union_left) (fun h => (ik h).trans subset_union_right)

theorem detour (X : Space V) (z : Route V u v) (h : z.visits a) (b : V) :
    ∃ w : Route V u v, w.count = z.count+2 ∧ w.cost X = z.cost X+2*X.dist a b ∧
      ∀ x, w.visits x ↔ x = b ∨ z.visits x := by
  induction z with
  | link u v =>
    change a = u at h
    subst a
    refine ⟨.join (.link u b) (.join (.link b u) (.link u v)),rfl,?_,?_⟩
    · simp only [cost,X.symm b u]; ring
    · intro x
      simp only [visits]
      tauto
  | join p q ih ik =>
    rw [visits] at h
    rcases h with h|h
    · obtain ⟨w,hw,he,hv⟩ := ih h
      refine ⟨.join w q,?_,?_,?_⟩
      · rw [count,count,hw]; omega
      · rw [cost,cost,he]; ring
      · intro x; simp only [visits,hv,or_assoc]
    · obtain ⟨w,hw,he,hv⟩ := ik h
      refine ⟨.join p w,?_,?_,?_⟩
      · rw [count,count,hw]; omega
      · rw [cost,cost,he]; ring
      · intro x; simp only [visits,hv]; tauto

end Tour.Route

namespace Network
variable {V E G : Type} [Fintype V] [Fintype E] {N : Network V E G}
    {S : Finset E} {U : Finset V}

theorem Tree.tour (h : N.Tree S U) :
    ∃ z : Route N.Vertex N.origin N.origin, z.count = 2*S.card+1 ∧
      z.cost N.metric ≤ 2*N.bill S ∧ ∀ v ∈ U, z.visits (N.project v) := by
  induction h with
  | root =>
    refine ⟨.link _ _,by simp [Route.count],?_,?_⟩
    · simp [Route.cost,N.metric.self,bill]
    · intro v hv
      rw [mem_singleton.mp hv]
      exact N.project_root
  | @grow S U e u v h hu hv hj he ih =>
    obtain ⟨z,hz,hm,ha⟩ := ih
    obtain ⟨w,hw,hp,hb⟩ := z.detour N.metric (ha u hu) (N.project v)
    have hr := (h.visits hu).mono (subset_univ S)
    have hs : N.Reach univ N.root v := hr.trans ⟨_,.edge (mem_univ e) hj⟩
    refine ⟨w,?_,?_,?_⟩
    · rw [hw,hz,card_insert_of_notMem he]; omega
    · rw [hp,bill,sum_insert he,Nat.cast_add]
      unfold bill at hm
      linarith only [hm,N.edge_metric hr hs hj]
    · intro x hx
      rw [hb]
      rcases mem_insert.mp hx with rfl|hx
      · exact Or.inl rfl
      · exact Or.inr (ha x hx)

theorem comparison [DecidableEq G] [Fintype G] (h : N.Feasible S) {a : Finset G}
    {B : ℝ} (hc : (N.bill S:ℝ) ≤ B) :
    Realizes N.metric N.serve N.origin N.origin (2*B) (2*Fintype.card V+1) a := by
  obtain ⟨⟨U,ht⟩,hs⟩ := h
  obtain ⟨z,hz,hb,hv⟩ := ht.tour
  refine ⟨z,hb.trans (mul_le_mul_of_nonneg_left hc (by norm_num)),?_,?_⟩
  · have := card_le_univ U
    have := ht.size
    omega
  · intro i _
    obtain ⟨v,hr,hi⟩ := hs i (mem_univ _)
    exact z.reports N.serve (hv v (ht.only hr)) (N.serve_project (hr.mono (subset_univ _)) hi)

end Network
end GroupSteiner
