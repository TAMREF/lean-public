import DirectedSteiner.Rounding.Allocation

/-! Share a single witness route per used prefix. This bounds the LP load on every original arc simultaneously, for the same incidence vector. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Paths
variable {V : Type} [Fintype V] {G : Net V} {A : Arcs V} {S : Shape} (H : Paths G A S)

def crosses (i : ℕ) (w : List V) (e : V × V) :=
  ∃ v ∈ G.terminals, H.node (i+1) v = w ∧ e ∈ H.arc i v

theorem flows (hs : A ⊆ G.arcs) (w : List V) :
    ∃ y : Vector V, ∀ i, i < S.levels → w ∈ words V (i+1) →
      G.Flow (fromEnd G.root w) (atEnd G.root w) (H.assign.cap w) y ∧
      ∀ e, y e ≤ if H.crosses i w e then 1 else 0 := by
  by_cases hw : H.used w
  · obtain ⟨v,hv,he⟩ := hw
    by_cases hl : ∃ i, i < S.levels ∧ w.length = i+1
    · obtain ⟨i,hi,hw⟩ := hl
      have he' := he
      rw [hw] at he'
      obtain ⟨y,hy,hb⟩ := Net.unit_flow ((H.legal i v).trans hs) (H.connects i hi v hv)
      rw [he'] at hy
      refine ⟨y,fun j _ hj => ?_⟩
      have ej : j = i := Nat.succ.inj ((in_words.mp hj).symm.trans hw)
      subst j
      rw [show H.assign.cap w = 1 from ite_eq_left (show H.used w from ⟨v,hv,he⟩)]
      refine ⟨hy,fun e => (hb e).trans ?_⟩
      by_cases hm : e ∈ H.arc i v
      · rw [incidence,ite_eq_left hm,ite_eq_left (show H.crosses i w e from ⟨v,hv,he',hm⟩)]
      · rw [incidence,ite_eq_right hm]; split <;> norm_num
    · exact ⟨0,fun i hi hw => (hl ⟨i,hi,in_words.mp hw⟩).elim⟩
  · refine ⟨0,fun i _ _ => ?_⟩
    rw [show H.assign.cap w = 0 from ite_eq_right hw]
    refine ⟨Net.zero_flow ..,fun e => ?_⟩
    simp only [Pi.zero_apply]; split <;> norm_num

theorem count {i : ℕ} (hi : i < S.levels) (e : V × V) :
    ∑ w ∈ words V (i+1), (if H.crosses i w e then (1 : ℝ) else 0) ≤
      2 * (S.arity i : ℝ) * incidence A e := by
  by_cases he : e ∈ A
  · obtain ⟨P,hP,hc⟩ := H.limit i hi e
    have hs : (words V (i+1)).filter (fun w => H.crosses i w e) ⊆ P := by
      intro w hw
      obtain ⟨v,hv,rfl,hv'⟩ := (mem_filter.mp hw).2
      exact hc v hv hv'
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,incidence,ite_eq_left he,mul_one]
    exact_mod_cast (card_le_card hs).trans hP
  · have hz : ∀ w, ¬H.crosses i w e := by
      rintro w ⟨v,_,_,hv⟩
      exact he (H.legal i v hv)
    simp [hz,incidence,he]

theorem integral (hs : A ⊆ G.arcs) (ht : G.terminals.Nonempty) :
    ∃ C : Copy V, C.toAllocation = H.assign ∧ C.Constraints G (incidence A) S := by
  choose y hy using H.flows hs
  refine ⟨⟨H.assign,y⟩,rfl,H.rules ht,fun i hi w hw => (hy w i hi hw).1,?_⟩
  intro i hi e _
  exact (sum_le_sum (fun w hw => (hy w i hi hw).2 e)).trans (H.count hi e)

end Paths

theorem represents {V : Type} [Fintype V] {G : Net V} {A : Arcs V} (hf : G.Feasible A)
    (ht : G.terminals.Nonempty) (S : Shape) (hh : G.terminals.card ≤ S.width 0) :
    ∃ C : Copy V, C.Constraints G (incidence A) S := by
  obtain ⟨H⟩ := shallow hf ht S hh
  obtain ⟨C,_,hc⟩ := H.integral hf.1 ht
  exact ⟨C,hc⟩

end DirectedSteiner.Rounding
