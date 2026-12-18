import DirectedSteiner.Reopt.Clock

/-! A wire is shared only in an initial splitting segment or a final merging segment. Middle wires are private even when the endpoints agree. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] {P : Plan X A T} {K : ℕ}
  {e f : A} {i j : ℕ}

def Before (P : Plan X A T) (e f : A) (i : ℕ) :=
  P.src e = P.src f ∧ i ≤ P.outward e ∧ i ≤ P.outward f

def After (P : Plan X A T) (K : ℕ) (e f : A) (i : ℕ) :=
  P.dst e = P.dst f ∧ P.len K e ≤ i+P.inward e ∧ P.len K f ≤ i+P.inward f

theorem Before.point (h : P.Before e f i) (K : ℕ) : P.point K e i = P.point K f i := by
  obtain ⟨hs,he,hf⟩ := h
  by_cases hi : i = 0
  · rw [hi,first,first,hs]
  · have hp := Nat.pos_of_ne_zero hi
    rw [Plan.point,Plan.point,P.split_tag K hp he,P.split_tag K hp hf,hs]

theorem Before.wire (h : P.Before e f (i+1)) (K : ℕ) : P.wire K e i = P.wire K f i :=
  Prod.ext (Before.point (i:=i) ⟨h.1,by have := h.2.1; omega,by have := h.2.2; omega⟩ K)
    (h.point K)

theorem After.point (h : P.After K e f i) (heq : P.rank (P.src e) = P.rank (P.src f))
    (hi : i ≤ P.len K e) : P.point K e i = P.point K f i := by
  obtain ⟨hs,he,hf⟩ := h
  have hl : P.len K e = P.len K f := congrArg (P.duration K) heq
  rcases hi.eq_or_lt with hx|hx
  · have hn : i ≠ 0 := by have := P.room K e; omega
    rw [Plan.point,Plan.point,symbol,symbol,ite_eq_right hn,ite_eq_right hn,ite_eq_left hx,
      ite_eq_left (hx.trans hl),hs,heq]
  · rw [Plan.point,Plan.point,P.merge_tag K hx he,P.merge_tag K (hx.trans_eq hl) hf,hs,heq]

theorem After.wire (h : P.After K e f i) (heq : P.rank (P.src e) = P.rank (P.src f))
    (hi : i < P.len K e) : P.wire K e i = P.wire K f i :=
  Prod.ext (h.point heq hi.le) (After.point (i:=i+1)
    ⟨h.1,by have := h.2.1; omega,by have := h.2.2; omega⟩ heq hi)

theorem same_point (hl : P.len K e = P.len K f) (hn : e ≠ f)
    (he : P.point K e i = P.point K f i) : P.Before e f i ∨ P.After K e f i := by
  have hs : P.symbol K e i = P.symbol K f i := congrArg Prod.snd he
  unfold symbol at hs
  rw [← hl] at hs
  by_cases h0 : i = 0
  · rw [ite_eq_left h0,ite_eq_left h0] at hs
    exact .inl ⟨(Prod.mk.inj (Sum.inl.inj hs)).2,by omega,by omega⟩
  rw [ite_eq_right h0,ite_eq_right h0] at hs
  by_cases ht : i = P.len K e
  · rw [ite_eq_left ht,ite_eq_left ht] at hs
    exact .inr ⟨(Prod.mk.inj (Sum.inl.inj hs)).2,by omega,by omega⟩
  rw [ite_eq_right ht,ite_eq_right ht] at hs
  by_cases ha : i ≤ P.outward e
  · rw [ite_eq_left ha] at hs
    split at hs
    · exact .inl ⟨(Prod.mk.inj (Sum.inl.inj hs)).2,ha,by assumption⟩
    · split at hs <;> simp at hs
  rw [ite_eq_right ha] at hs
  by_cases hb : P.len K e ≤ i+P.inward e
  · rw [ite_eq_left hb] at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hx; exact .inr ⟨(Prod.mk.inj (Sum.inl.inj hs)).2,hb,by omega⟩
      · simp at hs
  rw [ite_eq_right hb] at hs
  split at hs
  · simp at hs
  · split at hs
    · simp at hs
    · exact (hn (Sum.inr.inj hs)).elim

theorem Ordered.same_wire (h : P.Ordered) (he : P.active e) (hf : P.active f)
    (hi : i < P.len K e) (hj : j < P.len K f) (hw : P.wire K e i = P.wire K f j) :
    P.rank (P.src e) = P.rank (P.src f) ∧ i = j ∧
    (e = f ∨ P.Before e f (i+1) ∨ P.After K e f i) := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj hw
  obtain ⟨hr,rfl⟩ := h.start_sync he hf hi hj hx
  refine ⟨hr,rfl,?_⟩
  by_cases hn : e = f
  · exact .inl hn
  have hl : P.len K e = P.len K f := congrArg (P.duration K) hr
  rcases same_point hl hn hx with ha|ha
  · rcases same_point hl hn hy with hb|hb
    · exact .inr (.inl hb)
    · have := P.room K e
      have := ha.2.1
      have := hb.2.1
      omega
  · exact .inr (.inr ha)

end Plan
end DirectedSteiner.Reopt
