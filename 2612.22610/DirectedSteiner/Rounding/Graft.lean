import DirectedSteiner.Rounding.Canopy

/-! Insert a fresh terminal at a designated leaf. Keep the old label
when it too must be reached, and otherwise lengthen its entering path. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Canopy
variable {V : Type} {u v : V}

def change (u v : V) (keep : Bool) (S : Finset V) :=
  insert v (if keep then S else S.erase u)

theorem change_union {A B : Finset V} (hu : u ∈ A) (hv : v ∉ A ∪ B)
    (h : Disjoint A B) (keep : Bool) :
    Disjoint (change u v keep A) B ∧
      change u v keep A ∪ B = change u v keep (A ∪ B) := by
  obtain ⟨_,hb⟩ := not_or.mp (mt mem_union.mpr hv)
  have he := disjoint_left.mp h hu
  cases keep
  · simp only [change,Bool.false_eq_true,ite_false]
    refine ⟨disjoint_insert_left.mpr ⟨hb,h.mono_left (erase_subset ..)⟩,?_⟩
    ext w
    simp only [mem_union,mem_insert,mem_erase]
    by_cases hw : w = u
    · subst w; simp [he]
    · simp [hw,or_assoc]
  · simp [change,h,hb]

theorem graft {t : Canopy V} (ht : t.proper) (hu : u ∈ t.sites) (hv : v ∉ t.sites)
    (keep : Bool) :
    ∃ t' : Canopy V, t'.proper ∧ t'.root = t.root ∧ t'.sites = change u v keep t.sites ∧
      ∀ x, t'.load x ≤ t.load x + if x = (u,v) then 1 else 0 := by
  induction t with
  | leaf e =>
    rw [sites,mem_singleton] at hu
    subst u
    have he : v ≠ e.dst := by simpa [sites] using hv
    cases keep
    · refine ⟨leaf (e.extend v),trivial,rfl,by simp [sites,Leg.extend,change],?_⟩
      intro x
      simp only [load_leaf,Leg.extend,mem_insert]
      split_ifs <;> grind
    · refine ⟨fork e (leaf (Leg.wait e.dst)) (leaf (Leg.single e.dst v)),?_,rfl,?_,?_⟩
      · exact ⟨trivial,trivial,rfl,rfl,by simp [sites,Leg.wait,Leg.single,Ne.symm he]⟩
      · simp [sites,Leg.wait,Leg.single,change,pair_comm]
      · intro x
        simp [load_fork,load_leaf,Leg.wait,Leg.single]
  | fork e a b ha hb =>
    obtain ⟨hx,hy,h₁,h₂,hd⟩ := ht
    rw [sites] at hu hv ⊢
    rcases mem_union.mp hu with hl|hr
    · obtain ⟨A,hA,hR,hS,hc⟩ := ha hx hl (fun h => hv (mem_union_left _ h))
      obtain ⟨hD,hE⟩ := change_union hl hv hd keep
      refine ⟨fork e A b,⟨hA,hy,hR.trans h₁,h₂,hS.symm ▸ hD⟩,rfl,?_,?_⟩
      · rw [sites,hS,hE]
      · intro x; rw [load_fork,load_fork]; have := hc x; omega
    · obtain ⟨B,hB,hR,hS,hc⟩ := hb hy hr (fun h => hv (mem_union_right _ h))
      rw [union_comm a.sites b.sites] at hv
      obtain ⟨hD,hE⟩ := change_union hr hv hd.symm keep
      refine ⟨fork e a B,⟨hx,hB,h₁,hR.trans h₂,by rw [hS]; exact hD.symm⟩,rfl,?_,?_⟩
      · rw [sites,hS,union_comm,hE,union_comm b.sites]
      · intro x; rw [load_fork,load_fork]; have := hc x; omega

end Canopy
end DirectedSteiner.Rounding
