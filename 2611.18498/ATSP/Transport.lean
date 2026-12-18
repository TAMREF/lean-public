import ATSP.Scalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

noncomputable section


namespace ATSP

variable {U V : Type*} [Fintype U] [Fintype V]

/-- A coupling uses the given row and column marginals, including any zero entries. -/
structure Coupling (p : U → ℝ) (r : V → ℝ) where
  mass : U → V → ℝ
  nonneg : ∀ u v, 0 ≤ mass u v
  row : ∀ u, ∑ v, mass u v = p u
  col : ∀ v, ∑ u, mass u v = r v

def transportCost (Q C : U → V → ℝ) : ℝ := ∑ u, ∑ v, Q u v * C u v

def endpointValue (p : U → ℝ) (r : V → ℝ) (a : U → ℝ) (b : V → ℝ) : ℝ :=
  (∑ u, p u * a u) + ∑ v, r v * b v

theorem Coupling.transpose_value {p : U → ℝ} {r : V → ℝ} (Q : Coupling p r)
    (C : V → U → ℝ) :
    transportCost (fun v u => Q.mass u v) C = transportCost Q.mass (fun u v => C v u) :=
  Finset.sum_comm

theorem Coupling.endpointValue_eq {p : U → ℝ} {r : V → ℝ} (Q : Coupling p r)
    (a : U → ℝ) (b : V → ℝ) :
    transportCost Q.mass (fun u v => a u + b v) = endpointValue p r a b := by
  unfold transportCost endpointValue
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.sum_mul, Q.row]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, Q.col]

/-- Weak duality follows from the marginal equations. -/
theorem Coupling.weak_duality {p : U → ℝ} {r : V → ℝ} (Q : Coupling p r)
    {C : U → V → ℝ} {a : U → ℝ} {b : V → ℝ} (h : ∀ u v, a u + b v ≤ C u v) :
    endpointValue p r a b ≤ transportCost Q.mass C := by
  rw [← Q.endpointValue_eq]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h u v) (Q.nonneg u v)

/-- A unit coupling averages augmented path lengths bounded by the diameter. -/
theorem Coupling.transport_range {p : U → ℝ} {r : V → ℝ} (Q : Coupling p r)
    {C : U → V → ℝ} {a : U → ℝ} {b : V → ℝ} {d : ℝ}
    (hmass : ∑ u, p u = 1) (h : ∀ u v, C u v + (a u + b v) ≤ d) :
    transportCost Q.mass C + endpointValue p r a b ≤ d := by
  rw [← Q.endpointValue_eq]
  unfold transportCost
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  calc
    _ ≤ ∑ u, ∑ v, Q.mass u v * d := Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h u v) (Q.nonneg u v)
    _ = d := by simp_rw [← Finset.sum_mul, Q.row, hmass, one_mul]

/-- Lemma `lem:bounded-dual`. Optimality of the supplied prices is certified by
a coupling with the same value. All ports are included in the bounds. -/
theorem bounded_endpoint_prices [Nonempty U] [Nonempty V]
    {p : U → ℝ} {r : V → ℝ} (Q : Coupling p r)
    {C : U → V → ℝ} {d : ℝ} (hC : ∀ u v, 0 ≤ C u v ∧ C u v ≤ d)
    {a : U → ℝ} {b : V → ℝ} (h : ∀ u v, a u + b v ≤ C u v)
    (hopt : endpointValue p r a b = transportCost Q.mass C) :
    ∃ a' b', (∀ u, -(d / 2) ≤ a' u ∧ a' u ≤ d / 2) ∧
      (∀ v, -(d / 2) ≤ b' v ∧ b' v ≤ d / 2) ∧
      (∀ u v, a' u + b' v ≤ C u v) ∧ endpointValue p r a' b' = transportCost Q.mass C := by
  classical
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  let shift := (b v₀ - a u₀) / 2
  let a₁ := fun u => a u + shift
  let b₁ := fun v => b v - shift
  have hd := (hC u₀ v₀).1.trans (hC u₀ v₀).2
  have hab := (h u₀ v₀).trans (hC u₀ v₀).2
  have ha₁ (u : U) : a₁ u ≤ d / 2 := by
    dsimp [a₁, shift]
    linarith [hu₀ u (Finset.mem_univ u)]
  have hb₁ (v : V) : b₁ v ≤ d / 2 := by
    dsimp [b₁, shift]
    linarith [hv₀ v (Finset.mem_univ v)]
  let a' := fun u => max (-(d / 2)) (a₁ u)
  let b' := fun v => max (-(d / 2)) (b₁ v)
  have hhalf : -(d / 2) ≤ d / 2 := by linarith
  have hfeas (u : U) (v : V) : a' u + b' v ≤ C u v := by
    dsimp [a', b']
    rcases le_total (-(d / 2)) (a₁ u) with ha | ha
    · rw [max_eq_right ha]
      rcases le_total (-(d / 2)) (b₁ v) with hb | hb
      · rw [max_eq_right hb]
        dsimp [a₁, b₁]
        linarith [h u v]
      · rw [max_eq_left hb]
        linarith [ha₁ u, (hC u v).1]
    · have hb : b' v ≤ d / 2 := max_le hhalf (hb₁ v)
      rw [max_eq_left ha]
      change -(d / 2) + b' v ≤ C u v
      linarith [(hC u v).1]
  refine ⟨a', b', fun u => ⟨le_max_left .., max_le hhalf (ha₁ u)⟩,
    fun v => ⟨le_max_left .., max_le hhalf (hb₁ v)⟩, hfeas, le_antisymm
      (Q.weak_duality hfeas) ?_⟩
  rw [← hopt, ← Q.endpointValue_eq, ← Q.endpointValue_eq]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  apply mul_le_mul_of_nonneg_left _ (Q.nonneg u v)
  have ha : a₁ u ≤ a' u := le_max_right ..
  have hb : b₁ v ≤ b' v := le_max_right ..
  dsimp [a₁, b₁] at ha hb
  linarith

/-- A path attaining the diameter and its return path certify the first fresh score. -/
theorem diameter_backbone_score {q d cost coverage : ℝ} (hq : 0 ≤ q)
    (hc : cost ≤ 2 * d) (ha : d ≤ coverage) :
    cost - q * coverage ≤ (2 - q) * d := by
  linarith [mul_le_mul_of_nonneg_left ha hq]

/-- Averaging the score of a forward/return path pair under an optimal forward coupling. -/
theorem transport_backbone_score {p : U → ℝ} {r : V → ℝ} (Q : Coupling p r)
    {Cplus Cminus score : U → V → ℝ} {a : U → ℝ} {b : V → ℝ} {q F T : ℝ}
    (hq : 1 ≤ q) (hmass : ∑ u, p u = 1)
    (hF : transportCost Q.mass Cplus = F)
    (hT : T ≤ transportCost Q.mass Cminus)
    (hscore : ∀ u v, score u v ≤ Cplus u v - (q - 1) * Cminus u v - q * (a u + b v)) :
    ∃ u v, 0 < Q.mass u v ∧ score u v ≤ F - (q - 1) * T - q * endpointValue p r a b := by
  let bound := F - (q - 1) * T - q * endpointValue p r a b
  have hmass' : ∑ u, ∑ v, Q.mass u v = 1 := by simp_rw [Q.row]; exact hmass
  have hweighted : transportCost Q.mass score ≤ bound := by
    calc
      _ ≤ transportCost Q.mass (fun u v => Cplus u v - (q - 1) * Cminus u v -
          q * (a u + b v)) := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hscore u v) (Q.nonneg u v)
      _ = F - (q - 1) * transportCost Q.mass Cminus - q * endpointValue p r a b := by
        rw [← hF, ← Q.endpointValue_eq]
        unfold transportCost
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (q - 1),
          mul_left_comm _ q, ← Finset.mul_sum]
      _ ≤ bound := by
        dsimp [bound]
        linarith [mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hq)]
  by_contra! hnone
  have hpoint (u : U) (v : V) : 0 ≤ Q.mass u v * (score u v - bound) := by
    rcases (Q.nonneg u v).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul]
    · exact mul_nonneg hpos.le (sub_nonneg.mpr (hnone u v hpos).le)
  have hpos : ∃ u v, 0 < Q.mass u v := by
    by_contra! hzero
    have hz (u : U) (v : V) : Q.mass u v = 0 := le_antisymm (hzero u v) (Q.nonneg u v)
    simp [hz] at hmass'
  obtain ⟨u, v, huv⟩ := hpos
  have hsum : 0 < ∑ i, ∑ j, Q.mass i j * (score i j - bound) :=
    Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hpoint i j)
      ⟨u, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hpoint u j)
        ⟨v, Finset.mem_univ _, mul_pos huv (sub_pos.mpr (hnone u v huv))⟩⟩
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  rw [hmass', one_mul] at hsum
  exact (not_lt_of_ge hweighted) (sub_pos.mp hsum)

end ATSP
