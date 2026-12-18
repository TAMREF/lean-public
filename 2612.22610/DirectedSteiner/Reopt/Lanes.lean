import DirectedSteiner.Reopt.Sharing

/-! Every vertex can meet at most one exceptional arc. A merge entrance and a split exit cannot occur at the same vertex. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] {P : Plan X A T} {K : ℕ}
  {e f : A} {i j : ℕ}

namespace Ordered
variable (h : P.Ordered)

include h in
theorem exit (he : P.active e) (hf : P.active f) (hx : P.src e = P.src f)
    (hl : P.outward e = P.outward f) : e = f := by
  apply h.exits _ _ he hf hx
  unfold outward at hl
  cases ha : P.lane e <;> cases hb : P.lane f <;> simp [ha,hb] at hl ⊢
  exact Ports.id_inj hl

include h in
theorem entrance (he : P.active e) (hf : P.active f) (hx : P.dst e = P.dst f)
    (hl : P.inward e = P.inward f) : e = f := by
  unfold inward at hl
  split at hl
  · rename_i ha
    split at hl
    · rename_i hb; exact h.final _ _ he hf ha.1 hb.1 ha.2 hx
    · omega
  · split at hl
    · omega
    · exact Ports.id_inj (Nat.succ.inj hl)

include h in
theorem outgoing (he : P.active e) (hf : P.active f) (hi : i < P.len K e)
    (hj : j < P.len K f) (eq : P.point K e i = P.point K f j)
    (hx : i = P.outward e ↔ j = P.outward f) :
    P.wire K e i = P.wire K f j := by
  obtain ⟨hr,rfl⟩ := h.start_sync he hf hi hj eq
  by_cases hn : e = f
  · rw [hn]
  rcases same_point (congrArg (P.duration K) hr) hn eq with hb|hb
  · obtain ⟨hs,ha,hb⟩ := hb
    by_cases hi : i = P.outward e
    · exact (hn (h.exit he hf hs (hi.symm.trans (hx.mp hi)))).elim
    · exact Before.wire (i:=i) ⟨hs,by omega,by omega⟩ K
  · exact hb.wire hr hi

include h in
theorem incoming (he : P.active e) (hf : P.active f) (hi : i < P.len K e)
    (hj : j < P.len K f) (eq : P.point K e (i+1) = P.point K f (j+1))
    (hx : i+1+P.inward e = P.len K e ↔ j+1+P.inward f = P.len K f) :
    P.wire K e i = P.wire K f j := by
  obtain ⟨hr,rfl⟩ := h.end_sync he hf hi hj eq
  by_cases hn : e = f
  · rw [hn]
  have hl : P.len K e = P.len K f := congrArg (P.duration K) hr
  rcases same_point hl hn eq with hb|hb
  · exact hb.wire K
  · obtain ⟨hs,ha,hb⟩ := hb
    by_cases hm : i+1+P.inward e = P.len K e
    · have hf' := hx.mp hm
      exact (hn (h.entrance he hf hs (by omega))).elim
    · exact After.wire ⟨hs,by omega,by omega⟩ hr hi

include h in
theorem distinct (he : P.active e) (hf : P.active f) (hj : j < P.len K f)
    (hi : i = P.outward e) (hm : j+1+P.inward f = P.len K f) :
    P.point K e i ≠ P.point K f (j+1) := by
  intro heq
  by_cases hz : i = 0
  · rw [hz,first] at heq
    rcases P.hub_position K heq.symm with ⟨h₁,_⟩|⟨h₁,h₂⟩
    · omega
    have hz' : P.inward f = 0 := by omega
    rw [inward] at hz'
    split at hz'
    · rename_i hx
      rw [h₂] at hx
      have h₃ := h.step e he
      have h₄ := h.last (P.dst e)
      omega
    · omega
  · have hx := P.room K e
    by_cases ha : j+1 = P.len K f
    · rw [ha,h.end_point K hf] at heq
      rcases P.hub_position K heq with ⟨ht,_⟩|⟨ht,_⟩ <;> omega
    · have ht : P.symbol K e i = P.symbol K f (j+1) := congrArg Prod.snd heq
      rw [P.split_tag _ (by omega) hi.le,P.merge_tag _ (by omega) hm.ge] at ht
      simp at ht

end Ordered
end Plan
end DirectedSteiner.Reopt
