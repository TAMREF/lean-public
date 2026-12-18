import ATSP.SplitFlow
import ATSP.Transport

open scoped BigOperators

namespace ATSP

/-- Two endpoints of one fractional arc can be redirected independently. -/
theorem split_boundary_arc {x s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsx : s ≤ x) (htx : t ≤ x) :
    ∃ both tailOnly headOnly neither : ℝ,
      0 ≤ both ∧ 0 ≤ tailOnly ∧ 0 ≤ headOnly ∧ 0 ≤ neither ∧
      both + tailOnly = s ∧ both + headOnly = t ∧
      both + tailOnly + headOnly + neither = x := by
  let h := max 0 (s + t - x)
  have h₁ : 0 ≤ h := le_max_left ..
  have h₂ : h ≤ s := max_le hs (by linarith)
  have h₃ : h ≤ t := max_le ht (by linarith)
  have h₄ : s + t - x ≤ h := le_max_right ..
  exact ⟨h, s - h, t - h, x - s - t + h, h₁, by linarith, by linarith,
    by linarith, by ring, by ring, by ring⟩

/-- Re-pairing through a hub. Each entry-to-exit distance is bounded by
the cost of a prefix to the hub plus a suffix from it. -/
theorem hub_transport_bound {U V : Type*} [Fintype U] [Fintype V]
    {p : U → ℝ} {r : V → ℝ} (Q : Coupling p r) {D : U → V → ℝ}
    {prefixCost : U → ℝ} {suffixCost : V → ℝ} {R C : ℝ}
    (hpath : ∀ u v, D u v ≤ prefixCost u + suffixCost v)
    (hbudget : endpointValue p r prefixCost suffixCost ≤ R + C) :
    transportCost Q.mass D ≤ R + C := by
  calc
    _ ≤ transportCost Q.mass (fun u v => prefixCost u + suffixCost v) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hpath u v) (Q.nonneg u v)
    _ = endpointValue p r prefixCost suffixCost := Q.endpointValue_eq _ _
    _ ≤ R + C := hbudget

/-- Lemma `cov:repair-lemma`. Rounding pays the modified objective, and the
restored paths cost at most the integral prices charged for their visits. -/
theorem repair_accounting {I : Type*} [Fintype I] {fractional cancelled rounded repaired : ℝ}
    {R T : I → ℝ}
    (hround : rounded ≤ 2 * (fractional - cancelled - (∑ i, R i) + ∑ i, T i))
    (hrepair : repaired ≤ rounded) :
    repaired ≤ 2 * fractional - 2 * cancelled + 2 * ∑ i, (T i - R i) := by
  rw [Finset.sum_sub_distrib]
  linarith

theorem cover_cost {I : Type*} [Fintype I] {fractional cancelled rounded repaired : ℝ}
    {R T C : I → ℝ}
    (hround : rounded ≤ 2 * (fractional - cancelled - (∑ i, R i) + ∑ i, T i))
    (hrepair : repaired ≤ rounded)
    (hcharge : ∀ i, T i ≤ R i + C i) (hcancelled : (∑ i, C i) ≤ cancelled) :
    repaired ≤ 2 * fractional := by
  have h := repair_accounting hround hrepair
  have hs : (∑ i, (T i - R i)) ≤ ∑ i, C i :=
    Finset.sum_le_sum fun i _ => by linarith [hcharge i]
  linarith

/-- Bounds on integral visits after the three cases of the cover construction. -/
inductive CoverCase
  | forcedVisit
  | smallUpperCut (insideAtom : Bool)
  | cappedFlow
  deriving DecidableEq

def CoverCase.visitBounds : CoverCase → ℕ × ℕ × ℕ
  | .forcedVisit => (2, 2, 0)
  | .smallUpperCut true => (2, 1, 1)
  | .smallUpperCut false => (1, 2, 0)
  | .cappedFlow => (1, 1, 1)

/-- The three counts are lower visits, upper visits, and the extra repair
visit (including the redirected entering arc). A small-cut repair is attached
to the backbone, so it cannot count in a component disjoint from it. -/
theorem cover_degree (c : CoverCase) {lower upper repair : ℕ}
    (hl : lower ≤ c.visitBounds.1) (hu : upper ≤ c.visitBounds.2.1)
    (hr : repair ≤ c.visitBounds.2.2) :
    lower + upper + repair ≤ 4 ∧
    (lower = 0 → (∀ atom, c = .smallUpperCut atom → repair = 0) →
      lower + upper + repair ≤ 2) := by
  cases c with
  | forcedVisit => simp [CoverCase.visitBounds] at *; omega
  | smallUpperCut inside =>
    cases inside <;> simp [CoverCase.visitBounds] at * <;> omega
  | cappedFlow => simp [CoverCase.visitBounds] at *; omega

end ATSP

namespace ATSP

/-- Flow counts at the two copies of one auxiliary. Upward switches are
forbidden. Gates apply to the upper incoming or lower outgoing count. -/
structure AuxiliaryVisit where
  upperIn : ℕ
  lowerIn : ℕ
  upperOut : ℕ
  lowerOut : ℕ
  down : ℕ
  upperBalanced : upperIn = upperOut + down
  lowerBalanced : lowerIn + down = lowerOut

/-- An upper-entering auxiliary has one original visit when its upper
gate carries one unit. -/
theorem AuxiliaryVisit.upper_gate (a : AuxiliaryVisit)
    (hentry : a.lowerIn = 0) (hgate : a.upperIn = 1) :
    a.upperIn + a.lowerIn = 1 ∧ a.upperOut + a.lowerOut = 1 := by
  have hu := a.upperBalanced
  have hl := a.lowerBalanced
  omega

/-- A lower-exiting auxiliary has one original visit when its lower
gate carries one unit. -/
theorem AuxiliaryVisit.lower_gate (a : AuxiliaryVisit)
    (hexit : a.upperOut = 0) (hgate : a.lowerOut = 1) :
    a.upperIn + a.lowerIn = 1 ∧ a.upperOut + a.lowerOut = 1 := by
  have hu := a.upperBalanced
  have hl := a.lowerBalanced
  omega

end ATSP
