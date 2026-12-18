import DirectedSteiner.Rounding.Graft

/-! Rooted growth followed by reverse leaf insertion gives a binary tree
with exactly 2k−1 path records. No input arc occurs twice. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Canopy
variable {V : Type}

theorem changed {u v : V} {Y : Finset V} (hu : u ≠ v) (hv : v ∈ Y) :
    change u v (decide (u ∈ Y)) (insert u (Y.erase v)) = Y := by
  ext w
  by_cases hw : w = v
  · subst w; simp [change,hv]
  by_cases he : w = u
  · subst w; by_cases h : u ∈ Y <;> simp [change,h,hu]
  by_cases h : u ∈ Y <;> simp [change,h,hw,he]

theorem build {r : V} {U Y : Finset V} {A : Arcs V} (hg : Net.Grow r U A)
    (hs : Y ⊆ U) (hy : Y.Nonempty) :
    ∃ t : Canopy V, t.proper ∧ t.root = r ∧ t.sites = Y ∧ t.Thin A := by
  induction hg generalizing Y with
  | root =>
    have he : Y = {r} := by
      obtain ⟨x,hx⟩ := hy
      have h := mem_singleton.mp (hs hx)
      subst x
      exact Subset.antisymm hs (singleton_subset_iff.mpr hx)
    exact ⟨leaf (Leg.wait r),trivial,rfl,he.symm,fun e => by simp [load_leaf,Leg.wait]⟩
  | @add U A u v hg hu hv ih =>
    by_cases h : v ∈ Y
    · have ne : u ≠ v := by rintro rfl; exact hv hu
      have hY : insert u (Y.erase v) ⊆ U := insert_subset hu (by
        intro x hx
        obtain ⟨hx,hy⟩ := mem_erase.mp hx
        exact (mem_insert.mp (hs hy)).resolve_left hx)
      obtain ⟨t,ht,hr,he,hc⟩ := ih hY (insert_nonempty ..)
      have hl : u ∈ t.sites := by rw [he]; exact mem_insert_self ..
      have hn : v ∉ t.sites := fun h => hv (hY (he ▸ h))
      obtain ⟨w,hw,hw',hu',hm⟩ := graft ht hl hn (decide (u ∈ Y))
      refine ⟨w,hw,hw'.trans hr,by rw [hu',he,changed ne h],?_⟩
      intro x
      apply (hm x).trans
      by_cases hx : x = (u,v)
      · subst x
        have hf : (u,v) ∉ A := fun hf => hv (hg.ends _ hf).2
        have ht := hc (u,v)
        simp only [ite_eq_right hf] at ht
        simp [show t.load (u,v) = 0 by omega]
      · rw [ite_eq_right hx,add_zero]; exact hc.subset (subset_insert ..) x
    · have hY : Y ⊆ U := by
        intro x hx
        exact (mem_insert.mp (hs hx)).resolve_left (by rintro rfl; exact h hx)
      obtain ⟨t,ht,hr,he,hc⟩ := ih hY hy
      exact ⟨t,ht,hr,he,hc.subset (subset_insert ..)⟩

theorem compress [Fintype V] {G : Net V} {A : Arcs V} (hf : G.Feasible A)
    (ht : G.terminals.Nonempty) :
    ∃ t : Canopy V, t.proper ∧ t.root = G.root ∧ t.sites = G.terminals ∧
      t.Thin A ∧ t.legs.length + 1 = 2*G.terminals.card := by
  obtain ⟨hs,W,hw,hr⟩ := G.prune_spec A
  obtain ⟨t,hp,he,hk,hl⟩ := build hw (fun x hx => hr _ (hf.2 x hx)) ht
  exact ⟨t,hp,he,hk,hl.subset hs,by rw [t.compressed,← labels hp,hk]⟩

end Canopy
end DirectedSteiner.Rounding
