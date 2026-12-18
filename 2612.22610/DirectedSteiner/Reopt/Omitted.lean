import DirectedSteiner.Reopt.Reserve

/-! The missing bills can be summed by depth without division. Each depth charges a family of disjoint terminal sets. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}
variable [Fintype W] [Fintype C]
variable [Fintype Z] [∀ i, Fintype (V i)]

variable {D : Finset (EdgeID P)} {U : Reader P}

theorem chain_only (U : Reader P) (e : EdgeID P) (he : e ∈ (layout U).plan.supplied)
    (hp : (layout U).plan.cost e ≠ 0) : ∃ d, chain P d = e := by
  rcases e with (x|t)|e
  · rcases x with ⟨j,x⟩|d|p
    · induction j using Fin.cases with
      | zero => exact (hp rfl).elim
      | succ i =>
        apply False.elim ∘ hp
        change toll h W ((layout U).time (back P i.succ x)) = _
        rw [back_succ]
        exact price_odd i.val
    · exact ⟨d,rfl⟩
    · apply False.elim ∘ hp
      change price h W (2*h) = 0
      rw [price,ite_eq_right (by omega)]
  · apply False.elim ∘ hp
    cases t <;> exact price_odd h
  · exact nomatch ((layout U).plan.in_supplied.mp he).2

theorem missing_sum (U : Reader P) (D : Finset (EdgeID P)) :
    (layout U).plan.bill ((layout U).plan.omitted D) ≤
      ∑ i : Fin h, (missing D i).card * fee W i := by
  let L := (layout U).plan
  let s : Finset (Initial h W) := univ.sigma (missing D)
  have he : ∑ d ∈ s, L.cost (chain P d) =
      ∑ i : Fin h, (missing D i).card * fee W i := by
    simp only [s,L,sum_sigma,chain_cost,sum_const,smul_eq_mul]
  rw [← he]
  apply L.upper_list _ _ chain_inj
  intro e he hp
  obtain ⟨hs,hn⟩ := L.omitted_spec.mp he
  obtain ⟨⟨i,x⟩,rfl⟩ := chain_only U e hs hp
  exact ⟨_,mem_sigma.mpr ⟨mem_univ i,mem_filter.mpr ⟨mem_univ x,hn⟩⟩,rfl⟩

theorem omitted_bound (hs : (layout U).plan.Spans D) :
    Fintype.card C * Fintype.card W * (layout U).plan.bill ((layout U).plan.omitted D) ≤
      h * (P.graph.reached (ordinaryArcs D)).card := by
  apply le_trans (Nat.mul_le_mul_left _ (missing_sum U D))
  rw [Finset.mul_sum]
  have hr := sum_le_sum (s:=univ) (fun i _ => reserve hs i)
  simpa only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_assoc] using hr

end Exact
end DirectedSteiner.Reopt
