import DirectedSteiner.Reopt.Physical

/-! Each transition owns a disjoint block of K times its logical price many unit arcs. The unused routing allowance is independent of K. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T) (K : ℕ)

def middle (e : A) := (range (K*P.cost e)).image (fun i => P.wire K e (P.width+i))

theorem limits {e : A} {i : ℕ} (hi : i < K*P.cost e) :
    P.outward e ≤ P.width+i ∧ P.width+i+P.inward e < P.len K e ∧ P.width+i < P.len K e := by
  have ha := P.out_le e
  have hb := P.in_le e
  change i < K*P.toll (P.rank (P.src e)) at hi
  unfold width at *
  unfold len duration slack
  omega

theorem middle_subset (e : A) : P.middle K e ⊆ P.path K e := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  exact (P.in_path K).mpr ⟨_,(P.limits K (mem_range.mp hi)).2.2,rfl⟩

def bill (D : Finset A) := ∑ e ∈ D, P.cost e

def allowance := P.width * P.slack

def multiplier (Γₘ : ℕ) := Γₘ*(P.allowance+1)+1

theorem upper (D : Finset A) : (P.expand K D).card ≤ K*P.bill D + P.allowance := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun e _ => P.path_le K e)).trans
  have he : ∀ e, P.len K e = P.slack + K*P.cost e := fun _ => rfl
  simp only [he,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
  rw [add_comm]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (card_le_univ _))

variable {P K} {e f : A}

namespace Ordered
variable (h : P.Ordered)
include h in
theorem middle_card (he : P.active e) (K : ℕ) : (P.middle K e).card = K*P.cost e := by
  rw [middle,card_image_of_injOn,card_range]
  intro i hi j hj heq
  have ha := (P.limits K (mem_range.mp hi)).2.2
  have hb := (P.limits K (mem_range.mp hj)).2.2
  exact Nat.add_left_cancel (h.same_wire he he ha hb heq).2.1

include h in
theorem middle_disjoint (he : P.active e) (hf : P.active f) (hn : e ≠ f) (K : ℕ) :
    Disjoint (P.middle K e) (P.middle K f) := by
  apply disjoint_left.mpr
  intro w hw hw'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨j,hj,heq⟩ := mem_image.mp hw'
  obtain ⟨ha,hb,hc⟩ := P.limits K (mem_range.mp hi)
  have hd := (P.limits K (mem_range.mp hj)).2.2
  rcases (h.same_wire he hf hc hd heq.symm).2.2 with hx|hx|hx
  · exact hn hx
  · have := hx.2.1; omega
  · exact hb.not_ge hx.2.1

include h in
theorem lower {D : Finset A} (hv : P.Valid D) (K : ℕ) :
    K*P.bill D ≤ (P.expand K D).card := by
  have hs : D.biUnion (P.middle K) ⊆ P.expand K D := by
    apply biUnion_subset.mpr
    intro e he
    exact (P.middle_subset K e).trans (subset_biUnion_of_mem _ he)
  have hd : Set.PairwiseDisjoint (↑D : Set A) (P.middle K) :=
    fun e he f hf hn => h.middle_disjoint (hv e he) (hv f hf) hn K
  apply le_trans _ (card_le_card hs)
  rw [card_biUnion hd,bill,mul_sum]
  exact le_of_eq (sum_congr rfl (fun e he => (h.middle_card (hv e he) K).symm))

end Ordered
end Plan
end DirectedSteiner.Reopt
