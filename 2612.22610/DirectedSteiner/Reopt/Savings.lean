import DirectedSteiner.Reopt.FrameLift

/-! Only missing old transitions can pay for new decisions. Any improvement uses a main path all the way to at least one terminal. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt


namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T)
def omitted (D : Finset A) := P.supplied \ D

variable {P} {D : Finset A} {Γ : ℕ}

theorem Useful.cap (h : P.Useful Γ D) : P.bill (P.fresh D) ≤ Γ*P.bill (P.omitted D) := by
  have he : P.omitted D = P.supplied \ P.retained D := by
    ext e
    simp [omitted,retained]
    tauto
  have hh : P.bill (P.omitted D) + P.bill (P.retained D) = P.bill P.supplied := by
    rw [he]
    exact sum_sdiff (P.retain_old h.valid)
  have hc := h.charge
  rw [total,← hh,mul_add] at hc
  omega

theorem Useful.incomplete (h : P.Useful Γ D) (c : P.Protected) :
    ¬P.Spans (P.retained D) := by
  intro hs
  apply h.missing
  intro e he
  obtain ⟨t,ht⟩ := c.cut e he
  have hv : P.Valid (P.retained D) := fun f hf => h.valid _ (mem_filter.mp hf).1
  obtain ⟨f,hf,rfl⟩ := ht _ hv (hs t)
  rw [c.fixes f (hv _ hf) (mem_filter.mp hf).2]
  exact (mem_filter.mp hf).1

omit [Fintype A] in
theorem positive_bill {e : A} (hm : e ∈ D) (hp : 0 < P.cost e) :
    0 < P.bill D := hp.trans_le (single_le_sum (f:=P.cost) (fun _ _ => Nat.zero_le _) hm)

end Plan

namespace Frame
variable {X Y A T B : Type} {R : Frame X Y A T B} (H : R.Laws)

variable {D : Finset (Move X A T B)}

include H in
theorem via_old {x : Option X} (hr : R.plan.Arrive D (before x)) :
    R.plan.Arrive (R.plan.retained D) (before x) := by
  induction hh : R.time x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases x with
    | none => exact .root
    | some x =>
      obtain ⟨he,ha⟩ := old_in hr
      have hlt : R.time (R.prev x) < n := by
        rw [time_some,H.up] at hh
        omega
      have hm : stock x ∈ R.plan.retained D := mem_filter.mpr ⟨he,rfl⟩
      exact .step (ih _ hlt ha rfl) hm

include H in
theorem Laws.fresh_terminal [Fintype X] [Fintype A] [Fintype T] [Fintype B]
    {Γ : ℕ} (hu : R.plan.Useful Γ D) :
    ∃ b, finish b ∈ D ∧ R.plan.Arrive D (after (some (R.port b))) := by
  by_contra hh
  apply hu.incomplete H.protectedPlan
  intro t
  rcases terminal_in (hu.spans t) with ⟨he,ha⟩|⟨b,hb,ha,_⟩
  · have hm : close t ∈ R.plan.retained D := mem_filter.mpr ⟨he,rfl⟩
    exact .step (via_old H ha) hm
  · exact (hh ⟨b,hb,ha⟩).elim

theorem pay_le {a : A} (ha : takeArc a ∈ D) :
    R.plan.cost (takeArc a) ≤ R.plan.bill (R.plan.fresh D) :=
  single_le_sum (f:=R.plan.cost) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨ha,Bool.false_ne_true⟩)


end Frame
end DirectedSteiner.Reopt
