import ATSP.Scalar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow

open scoped BigOperators

namespace ATSP

noncomputable section

def mergingCoefficient (γ ε θ : ℝ) : ℝ := γ / (1 - ε) + 2 * γ / (γ - 1) + ε / θ

theorem passage_price {θ y d D : ℝ} (hθ : θ ≤ 1) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hD : D ≤ d) :
    θ * (2 * y + d) ≤ 2 * y + max (θ * d) D ∧
    2 * y + max (θ * d) D ≤ 2 * y + d ∧
    2 * y + D ≤ 2 * y + max (θ * d) D := by
  have hmax : max (θ * d) D ≤ d := max_le (mul_le_of_le_one_left hd hθ) hD
  constructor
  · have h := mul_le_of_le_one_left hy hθ
    linarith [le_max_left (θ * d) D]
  exact ⟨add_le_add_right hmax _, add_le_add_right (le_max_right ..) _⟩

/-- The two tests that fail in the final stage give a raw-cost threshold
and a bound in terms of the passages at the anchor index. -/
theorem failed_restart_tests {γ θ slack raw anchor outside : ℝ}
    (hγ : 1 < γ) (hθ : 0 < θ) (hraw : θ * raw ≤ anchor + outside)
    (htest₁ : (γ - 1) * (anchor + outside) ≤ slack)
    (htest₂ : γ * outside ≤ anchor + outside) :
    raw ≤ (1 / ((γ - 1) * θ)) * slack ∧
    anchor + outside ≤ (γ / (γ - 1)) * anchor := by
  have hg := sub_pos.mpr hγ
  have hgθ := mul_pos hg hθ
  constructor
  · rw [one_div_mul_eq_div, le_div_iff₀ hgθ]
    have hm := mul_le_mul_of_nonneg_left hraw hg.le
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    nlinarith

/-- The restart retains only objects whose surplus pays for the overlap. -/
theorem restart_slack {I : Type*} [Fintype I] {ε initial new : ℝ} {slack overlap : I → ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hnew : initial + ε * (∑ i, overlap i) +
      (∑ i, max (slack i - overlap i) 0) < new) :
    initial + (ε / 2) * ((∑ i, overlap i) + ∑ i, slack i) < new := by
  have hterm (i : I) :
      (ε / 2) * slack i ≤ (ε / 2) * overlap i + max (slack i - overlap i) 0 := by
    rcases le_total (slack i) (overlap i) with h | h
    · linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ε / 2 by positivity),
        le_max_right (slack i - overlap i) 0]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have hh := mul_le_of_le_one_left (sub_nonneg.mpr h) (show ε / 2 ≤ 1 by linarith)
      linarith
  have hs : (∑ i, (ε / 2) * slack i) ≤
      ∑ i, ((ε / 2) * overlap i + max (slack i - overlap i) 0) :=
    Finset.sum_le_sum fun i _ => hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith

/-- A restart strictly increases the potential by at least one baseline term. -/
theorem restart_potential {I : Type*} [Fintype I] {n : ℕ}
    {ε base initial new overlap : ℝ} {slack : I → ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hscale : 1 ≤ (n : ℝ) * (ε / 2))
    (hbase : 0 ≤ base) (hinit : base ≤ initial) (ht : base ≤ overlap)
    (hs : ∀ i, 0 ≤ slack i ∧ slack i ≤ initial)
    (hnew : initial + (ε / 2) * (overlap + ∑ i, slack i) < new) :
    initial ^ n + (∑ i, slack i ^ n) + base ^ n < new ^ n := by
  let total := overlap + ∑ i, slack i
  let bump := (ε / 2) * total
  have hinit₀ := hbase.trans hinit
  have htotal : 0 ≤ total :=
    add_nonneg (hbase.trans ht) (Finset.sum_nonneg fun i _ => (hs i).1)
  have hbump : 0 ≤ bump := mul_nonneg (by positivity) htotal
  have hn' : n - 1 + 1 = n := by omega
  have hp (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ initial) :
      s ^ n ≤ initial ^ (n - 1) * s := by
    conv_lhs => rw [← hn', pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀ hs₁ _) hs₀
  have hsum : (∑ i, slack i ^ n) ≤ initial ^ (n - 1) * ∑ i, slack i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hp _ (hs i).1 (hs i).2
  have hL := (hp base hbase hinit).trans
    (mul_le_mul_of_nonneg_left ht (pow_nonneg hinit₀ _))
  have hscale' := mul_le_mul_of_nonneg_right hscale
    (mul_nonneg (pow_nonneg hinit₀ (n - 1)) htotal)
  have hpoly : initial ^ (n - 1) * total ≤ (n : ℝ) * initial ^ (n - 1) * bump := by
    dsimp [bump]
    calc
      _ = 1 * (initial ^ (n - 1) * total) := by ring
      _ ≤ ((n : ℝ) * (ε / 2)) * (initial ^ (n - 1) * total) := hscale'
      _ = _ := by ring
  calc
    _ ≤ initial ^ n + initial ^ (n - 1) * total := by
      dsimp [total]
      linarith
    _ ≤ initial ^ n + (n : ℝ) * initial ^ (n - 1) * bump := by linarith
    _ ≤ (initial + bump) ^ n := pow_add_mul_le_add_pow hinit₀ (by positivity) n
    _ < new ^ n := pow_lt_pow_left₀ hnew (add_nonneg hinit₀ hbump) (by omega)

/-- A uniform potential increment bounds the number of restarts, independently
of the magnitude of the smallest nonzero input arc cost. -/
theorem restart_count (potential : ℕ → ℝ) {steps exponent : ℕ} {base cap : ℝ}
    (hbase : 0 < base) (hstart : 0 ≤ potential 0)
    (hcap : potential steps ≤ cap ^ exponent)
    (hstep : ∀ n < steps, potential n + base ^ exponent ≤ potential (n + 1)) :
    (steps : ℝ) ≤ (cap / base) ^ exponent := by
  have hbound (n : ℕ) (hn : n ≤ steps) : (n : ℝ) * base ^ exponent ≤ potential n := by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add (ih (by omega)) le_rfl).trans (hstep n (by omega))
  rw [div_pow, le_div_iff₀ (pow_pos hbase _)]
  exact (hbound steps le_rfl).trans hcap

/-- The final charging inequality. The inputs separately account for the
initialization, the successful searches, and the preterminal covers. -/
theorem merging_cost {V : Type*} [Fintype V] {γ ε θ lifted init search covers : ℝ}
    {budget rawTotal : ℝ} {finalPrice : V → ℝ} {anchorCharge : V → ℝ}
    (hγ : 1 < γ) (hθ : 0 < θ) (hε : 0 ≤ ε)
    (hlift : lifted ≤ init + search + covers)
    (hinit : init + search ≤ budget)
    (hbudget : budget ≤ γ / (1 - ε) * (∑ v, finalPrice v) + ε * rawTotal)
    (hcover : covers ≤ γ / (γ - 1) * ∑ v, anchorCharge v)
    (hdegree : ∀ v, anchorCharge v ≤ 2 * finalPrice v)
    (hprice : θ * rawTotal ≤ ∑ v, finalPrice v) :
    lifted ≤ mergingCoefficient γ ε θ * ∑ v, finalPrice v := by
  have hg : 0 ≤ γ / (γ - 1) := div_nonneg (by linarith) (by linarith)
  have hs : (∑ v, anchorCharge v) ≤ 2 * ∑ v, finalPrice v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hdegree v
  have hc := mul_le_mul_of_nonneg_left hs hg
  have hr : rawTotal ≤ (∑ v, finalPrice v) / θ := by
    rw [le_div_iff₀ hθ]
    simpa [mul_comm] using hprice
  have hr' := mul_le_mul_of_nonneg_left hr hε
  unfold mergingCoefficient
  rw [add_mul, add_mul]
  have h₁ : (2 * γ / (γ - 1)) = 2 * (γ / (γ - 1)) := by ring
  have h₂ : ε / θ * (∑ v, finalPrice v) = ε * ((∑ v, finalPrice v) / θ) := by ring
  rw [h₁, h₂]
  nlinarith

end
end ATSP
