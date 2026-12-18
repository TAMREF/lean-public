import GroupSteiner.Main.Size

/-! Polynomial scan counts. The accounting charges the complete matrix and
incidence scans, a construction scan per graph visit and an edge-table scan
per output link. It counts all levels even if preprocessing would return. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Search Tour

namespace Greedy
variable {G : Type} [DecidableEq G]
    (f : ℕ) (report : Finset G → Finset G) (units : Finset G → ℕ)

def meter : ℕ → Finset G → ℕ
  | 0, _ => 0
  | n+1, a =>
    if a = ∅ then 0
    else units a + if a.card ≤ f*(report a).card then meter n (a \ report a) else 0

theorem meter_bound {E : Type} (edges : Finset G → Finset E)
    {B : ℕ} (hc : ∀ a, units a ≤ B) (n : ℕ) (a : Finset G) :
    meter f report units n a ≤ (run f report edges n a).calls * B := by
  induction n generalizing a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [meter,run]
    by_cases ha : a = ∅
    · rw [ite_eq_left ha]; exact Nat.zero_le _
    rw [ite_eq_right ha,ite_eq_right ha]
    by_cases ht : a.card ≤ f*(report a).card
    · simp only [ite_eq_left ht,Nat.succ_mul]
      rw [add_comm]
      exact Nat.add_le_add (ih _) (hc a)
    · simpa only [ite_eq_right ht,add_zero,one_mul] using hc a

end Greedy

/-- Explicit polynomials. The exponents are absolute constants. -/
def callBase (m : ℕ) := (64*m)^4*m
def callPoly (m : ℕ) :=
  callBase m ^ totalDegree + callBase m ^ searchDegree *
    (callBase m ^ scaleDegree + m^5) + (2*(64*m)^8+1)*m

def workPoly (m : ℕ) :=
  m^5 + (3*m+1) * (m^5 + roundsConstant*m*m * callPoly m)

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] [DecidableEq G]

namespace Network
variable (N : Network V E G)

def tableSites (V E G : Type) [Fintype V] [Fintype E] [Fintype G] :=
  (Fintype.card V+1)^3 * (Fintype.card E+1) * (Fintype.card G+1)

def callSites (j : ℕ) (a : Finset G) :=
  let h := N.budget_real j
  let r := search (N.recursive h) a
  r.slots + r.visits * (2^(32*N.layout.P.S) + tableSites V E G) +
    ((N.links h a).length+1)*(Fintype.card E+1)

def sites := tableSites V E G + ∑ j ∈ N.levels,
  (tableSites V E G + Greedy.meter N.divisor (N.reward j) (N.callSites j) N.rounds N.pending)

end Network

namespace Instance
variable (I : Instance V E G)

omit [DecidableEq G] in
theorem base_bound : polyBase I.integral.layout.P (Fintype.card G) ≤ callBase I.size := by
  have hv := I.size_parts.2.1
  have hg := I.size_parts.2.2.2.1
  have h : 2^I.integral.layout.P.b ≤ (64*I.size)^4 :=
    (param_poly I.integral.size_pos).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 64 (by omega)) 4)
  exact Nat.mul_le_mul h hg

omit [DecidableEq G] in
theorem tables : Network.tableSites V E G ≤ I.size^5 := by
  obtain ⟨_,hv,he,hg,_⟩ := I.size_parts
  calc
    _ ≤ I.size^3 * I.size * I.size :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) he) hg
    _ = _ := by ring

omit [DecidableEq G] in
theorem links_bound : I.integral.layout.M ≤ (64*I.size)^8 := by
  have hv := I.size_parts.2.1
  exact (Layout.M_poly I.integral.size_pos).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)

omit [DecidableEq G] in
theorem pairs_bound : 2^(32*I.integral.layout.P.S) ≤ callBase I.size ^ scaleDegree := by
  let P := I.integral.layout.P
  have h : 2^(32*P.S) ≤ scale P (Fintype.card G) := exp_le_scale P _ le_rfl
  exact h.trans ((scale_pow P _).trans (Nat.pow_le_pow_left I.base_bound _))

theorem sites_per_search (j : ℕ) (a : Finset G) : I.integral.callSites j a ≤ callPoly I.size := by
  let N := I.integral
  have h := N.budget_real j
  obtain ⟨_,_,_,hv,hs⟩ := prop_solver (N.recursive h) a
  have hl := (N.output_spec h a).1.trans (Nat.mul_le_mul_left 2 I.links_bound)
  exact Nat.add_le_add (Nat.add_le_add (hs.trans (Nat.pow_le_pow_left I.base_bound _))
    (Nat.mul_le_mul (hv.trans (Nat.pow_le_pow_left I.base_bound _))
      (Nat.add_le_add I.pairs_bound I.tables)))
    (Nat.mul_le_mul (Nat.succ_le_succ hl) I.size_parts.2.2.1)

theorem sites_bound : I.integral.sites ≤ workPoly I.size := by
  let N := I.integral
  apply Nat.add_le_add I.tables
  let B := I.size^5 + roundsConstant*I.size*I.size*callPoly I.size
  apply le_trans (b:=∑ _j ∈ N.levels, B)
  · apply sum_le_sum
    intro j _
    have h := Greedy.meter_bound N.divisor (N.reward j) (N.callSites j)
      (N.charged j) (I.sites_per_search j) N.rounds N.pending
    exact Nat.add_le_add I.tables (h.trans (Nat.mul_le_mul_right _
      ((N.trial_cost j).trans I.call_count)))
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right B I.level_count

end Instance
end GroupSteiner
