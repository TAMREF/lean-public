import DirectedSteiner.Reopt.Physical

/-! Project a partial physical path. At a split the preceding wires can be transferred to the new exit. At a merge the next wire is already the requested one. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T) (K : ℕ)

def Follow (F : Finset (P.Wire K)) (e : A) (i : ℕ) :=
  P.Arrive (P.collapse K F) (P.src e) ∧ ∀ j < i, P.wire K e j ∈ F

def Ready (F : Finset (P.Wire K)) (v : P.Vertex K) :=
  (∃ x, v = P.hub K x ∧ P.Arrive (P.collapse K F) x) ∨
  (∃ e, P.active e ∧ ∃ i, 0 < i ∧ i < P.len K e ∧ v = P.point K e i ∧ P.Follow K F e i)

variable {P K} {F : Finset (P.Wire K)} {e f : A} {i j : ℕ}

theorem Follow.more (h : P.Follow K F e i) (hw : P.wire K e i ∈ F) :
    P.Follow K F e (i+1) := by
  refine ⟨h.1,fun j hj => ?_⟩
  by_cases h' : j = i
  · exact h' ▸ hw
  · exact h.2 j (by omega)

theorem Follow.switch (h : P.Follow K F e i) (he : P.Before e f i) :
    P.Follow K F f i := by
  refine ⟨he.1 ▸ h.1,fun j hj => ?_⟩
  have hb : P.Before e f (j+1) := ⟨he.1,hj.trans_le he.2.1,hj.trans_le he.2.2⟩
  rw [← hb.wire]
  exact h.2 j hj

namespace Ordered
variable (h : P.Ordered)

include h in
theorem advance (he : P.active e) (hi : i < P.len K e) (hp : P.Follow K F e i)
    (hw : P.wire K e i ∈ F) : P.Ready K F (P.point K e (i+1)) := by
  have hm := hp.more hw
  rcases (show i+1 ≤ P.len K e from hi).eq_or_lt with ht|ht
  · change i+1 = P.len K e at ht
    refine .inl ⟨_,ht ▸ h.end_point K he,.step hm.1 ((P.in_collapse K).mpr ⟨he,?_⟩)⟩
    intro w hw'
    obtain ⟨j,hj,rfl⟩ := (P.in_path K).mp hw'
    exact hm.2 j (by omega)
  · exact .inr ⟨e,he,i+1,by omega,ht,rfl,hm⟩

include h in
theorem arrive (he : P.active e) (hi : i < P.len K e)
    (hv : P.Ready K F (P.point K e i)) (hw : P.wire K e i ∈ F) :
    P.Ready K F (P.point K e (i+1)) := by
  rcases hv with ⟨x,hx,hr⟩|⟨f,hf,j,_,hj,hx,hy⟩
  · rcases P.hub_position K hx with ⟨rfl,rfl⟩|⟨hh,_⟩
    · exact h.advance he hi ⟨hr,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩ hw
    · omega
  · obtain ⟨hl,rfl⟩ := h.start_sync he hf hi hj hx
    by_cases hn : f = e
    · subst f; exact h.advance he hi hy hw
    rcases same_point (congrArg (P.duration K) hl.symm) hn hx.symm with hb|hb
    · exact h.advance he hi (hy.switch hb) hw
    · have eq := hb.wire hl.symm hj
      rw [← eq] at hw
      rw [← (Prod.mk.inj eq).2]
      exact h.advance hf hj hy hw

theorem projects (hf : (h.graph K).Valid F) {x : X}
    (hr : Reach (h.graph K).root F (P.hub K x)) : P.Arrive (P.collapse K F) x := by
  have all : ∀ v, Reach (h.graph K).root F v → P.Ready K F v := by
    intro v hv
    induction hv with
    | root => exact .inl ⟨P.root,rfl,.root⟩
    | @step a b _ hw ih =>
      obtain ⟨e,he,hp⟩ := hf hw
      obtain ⟨i,hi,hh⟩ := (P.in_path K).mp hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact h.arrive he hi ih hw
  rcases all _ hr with ⟨y,hy,hp⟩|⟨e,he,i,hl,hi,hy,_⟩
  · exact (P.hub_inj K hy).symm ▸ hp
  · rcases P.hub_position K hy.symm with ⟨h',_⟩|⟨h',_⟩ <;> omega

theorem collapse_spans (hf : (h.graph K).Valid F) (hs : (h.graph K).Spans F) :
    P.Spans (P.collapse K F) := fun t => h.projects hf (hs t)

end Ordered
end Plan
end DirectedSteiner.Reopt
