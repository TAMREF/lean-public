import ATSP.Components
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ATSP.Network

variable {V A Q E : Type*}

/-- Once the completed pieces connect each quotient fiber, any realized quotient
edge can be used from any point in its tail fiber to any point in its head fiber.
A realization may itself be a walk, for instance after expanding a return path. -/
theorem lift_quotient_reach (G : Network V A) (K : Network Q E)
    (F : A → ℕ) (H : E → ℕ) (π : V → Q)
    (fibers : ∀ u v, π u = π v → G.weakReach F u v)
    (realize : ∀ e, 0 < H e → ∃ u v, π u = K.tail e ∧ π v = K.head e ∧ G.weakReach F u v)
    {x y : V} (h : K.weakReach H (π x) (π y)) : G.weakReach F x y := by
  suffices ∀ q, K.weakReach H (π x) q → ∀ v, π v = q → G.weakReach F x v from
    this (π y) h y rfl
  intro q hq
  induction hq with
  | refl => exact fun v hv => fibers x v hv.symm
  | tail _ hstep ih =>
    intro v hv
    obtain ⟨e, he, hforward | hreverse⟩ := hstep
    · obtain ⟨a, b, ha, hb, hab⟩ := realize e he
      exact (ih a (ha.trans hforward.1)).trans
        (hab.trans (fibers b v (hb.trans (hforward.2.trans hv.symm))))
    · obtain ⟨a, b, ha, hb, hab⟩ := realize e he
      exact (ih b (hb.trans hreverse.1)).trans
        ((G.weakReach_symm hab).trans (fibers a v (ha.trans (hreverse.2.trans hv.symm))))

/-- A marked path is charged to an actual component. Its weight is bounded by
that component's coverage by inclusion of the sets that it meets. -/
theorem path_coverage_mono {I : Type*} {pathHits componentHits : Finset I}
    (weight : I → ℝ) (hweight : ∀ i, 0 ≤ weight i) (h : pathHits ⊆ componentHits) :
    pathHits.sum weight ≤ componentHits.sum weight :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hweight i)

end ATSP.Network

namespace ATSP

open scoped BigOperators

/-- Each charged visit is priced using the same canonical path as its dual constraint. -/
theorem lift_correction {D a b scale inflation : ℝ} (hscale : 0 ≤ scale)
    (hprice : a + b ≤ D) :
    D - inflation + scale * (a + b) ≤ (1 + scale) * D - inflation := by
  have h := mul_le_mul_of_nonneg_left hprice hscale
  linarith

/-- The terminal cover pays a correction per visit. The positive part permits
fewer than four charged visits even if a visit has a negative correction. -/
theorem terminal_corrections {I : Type*} (visits : Finset I) {correction : I → ℝ}
    {diameter inflation scale : ℝ} (hcount : visits.card ≤ 4)
    (h : ∀ i ∈ visits, correction i ≤ (1 + scale) * diameter - inflation) :
    (∑ i ∈ visits, correction i) ≤ 4 * max ((1 + scale) * diameter - inflation) 0 := by
  let cap := max ((1 + scale) * diameter - inflation) 0
  have hc : 0 ≤ cap := le_max_right ..
  have hcard : (visits.card : ℝ) ≤ 4 := by exact_mod_cast hcount
  calc
    _ ≤ ∑ _ ∈ visits, cap := Finset.sum_le_sum fun i hi => (h i hi).trans (le_max_left ..)
    _ = (visits.card : ℝ) * cap := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hc

end ATSP
