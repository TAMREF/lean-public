import DirectedSteiner.Reopt.Certified
import DirectedSteiner.Reopt.Private

/-! A strict improvement cannot result from a rounding error in the routing allowance. The scale separates consecutive integer logical prices for every permitted increase. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Plan
variable {X A T : Type} [Fintype A] (P : Plan X A T)

def retained (D : Finset A) := D.filter P.old
def fresh (D : Finset A) := D.filter (fun e => ¬P.old e)
def total (Γ : ℕ) (D : Finset A) := Γ*P.bill (P.retained D) + P.bill (P.fresh D)

theorem retain_old {D : Finset A} (hv : P.Valid D) : P.retained D ⊆ P.supplied := by
  intro e he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  exact P.in_supplied.mpr ⟨hv e ha,hb⟩

theorem expand_mono (K : ℕ) {D D' : Finset A} (hs : D ⊆ D') :
    P.expand K D ⊆ P.expand K D' :=
  biUnion_subset.mpr fun _ he => subset_biUnion_of_mem _ (hs he)

variable {P} {D : Finset A} {Γ Γₘ K : ℕ} {F : Finset (P.Wire K)}

theorem Coloring.toll (h : P.Coloring) (hv : P.Valid D) (Γ K : ℕ) :
    K*P.total Γ D ≤ revised (P.original K) Γ (P.expand K D) := by
  have ho : P.Valid (P.retained D) := fun e he => hv e (mem_filter.mp he).1
  have hn : P.Valid (P.fresh D) := fun e he => hv e (mem_filter.mp he).1
  have hs : P.expand K (P.retained D) ⊆ P.original K := P.expand_mono K (P.retain_old hv)
  have hd : Disjoint (P.original K) (P.expand K (P.fresh D)) :=
    h.disjoint hn (fun _ he => (mem_filter.mp he).2) K
  have hu : P.expand K (P.retained D) ∪ P.expand K (P.fresh D) ⊆ P.expand K D :=
    union_subset (P.expand_mono K (filter_subset ..)) (P.expand_mono K (filter_subset ..))
  apply le_trans _ (revised_mono (P.original K) Γ hu)
  have he : revised (P.original K) Γ (P.expand K (P.retained D)) =
      Γ*(P.expand K (P.retained D)).card := by
    unfold revised
    apply Eq.trans (b:=∑ _e ∈ P.expand K (P.retained D), Γ)
    · exact sum_congr rfl (fun _ he => ite_eq_left (hs he))
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [total,mul_add,mul_left_comm K Γ]
  apply (Nat.add_le_add (Nat.mul_le_mul_left Γ (h.lower ho K)) (h.lower hn K)).trans_eq
  rw [← he,← revised_new Γ hd]
  exact (sum_union (hd.mono_left hs)).symm

theorem scale_gap (P : Plan X A T) (hg : Γ ≤ Γₘ) : Γ * P.allowance < P.multiplier Γₘ := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hg)
  rw [multiplier,Nat.mul_succ]
  omega

theorem Coloring.improve (h : P.Coloring) {F : Finset (P.Wire (P.multiplier Γₘ))}
    (hg : Γ ≤ Γₘ)
    (hf : revised (P.original (P.multiplier Γₘ)) Γ F < Γ*(P.original (P.multiplier Γₘ)).card) :
    let D := P.collapse (P.multiplier Γₘ) F
    (¬P.supplied ⊆ D) ∧ P.total Γ D ≤ Γ*P.bill P.supplied := by
  let K := P.multiplier Γₘ
  let D := P.collapse K F
  constructor
  · intro hs
    have ho : P.original K ⊆ F := (P.expand_mono K hs).trans (P.inside K F)
    exact hf.not_ge ((revised_old (P.original K) Γ).symm.trans_le
      (revised_mono (P.original K) Γ ho))
  · have ht := (h.toll (P.collapsed K F) Γ K).trans
      (revised_mono _ _ (P.inside K F))
    have hu : K*P.total Γ D < Γ*(K*P.bill P.supplied + P.allowance) :=
      (lt_of_le_of_lt ht hf).trans_le (Nat.mul_le_mul_left _ (P.upper K P.supplied))
    by_contra! hn
    have hn' : Γ*P.bill P.supplied+1 ≤ P.total Γ D := hn
    have he := Nat.mul_le_mul_left K hn'
    rw [Nat.mul_succ] at he
    rw [mul_add,mul_left_comm Γ K] at hu
    have := P.scale_gap hg
    unfold K at *
    omega

end Plan
end DirectedSteiner.Reopt
