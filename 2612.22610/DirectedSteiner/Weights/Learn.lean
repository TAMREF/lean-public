import DirectedSteiner.Weights.Experts

/-! The number of updates is a polynomial in j, k and n. A smaller learning rate permits a single upper bound on cost computed from shortest paths. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace MW
variable {T I : Type} {E : Experts T I} {f : T → I} {b : ℝ} {j k N : ℕ}

def denominator (j k : ℕ) := 4*j*k^2
def rate (j k : ℕ) : ℝ := 1 / denominator j k
def time (j k N : ℕ) := (denominator j k)^2 * (j*N+1)

def run (E : Experts T I) (j N : ℕ) :=
  E.best (rate j E.labels.card) (time j E.labels.card N) (Experts.initial T I)

theorem interval (hj : 0 < j) (hk : 0 < k) :
    0 < rate j k ∧ rate j k ≤ 1/2 := by
  have hh : (2:ℝ) ≤ denominator j k := by
    have hh : 2 ≤ denominator j k :=
      (show 2 ≤ 4*j by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast hh
  rw [rate]
  exact ⟨one_div_pos.mpr (by linarith),
    one_div_le_one_div_of_le (by norm_num) hh⟩

theorem run_good (hl : E.Stable) (hj : 0 < j) (hk : 0 < E.labels.card) (N : ℕ) :
    E.Good (run E j N) :=
  E.start.best hl (interval hj hk).1.le (interval hj hk).2 _

theorem payoff (hj : 0 < j) (hk : 0 < k) (N : ℕ) {a : ℝ}
    (ha : (time j k N:ℝ) * (rate j k * (a - b - k * rate j k)) ≤ k * ((j:ℝ)*N)) :
    a ≤ b + 1 / (2*(j:ℝ)*k) := by
  have hp := (interval hj hk).1
  have ht : 0 < time j k N := by unfold time denominator; positivity
  have h : (time j k N:ℝ) * (rate j k * (k * rate j k)) = k * ((j:ℝ)*N+1) := by
    have hd : (denominator j k:ℝ) ≠ 0 := by unfold denominator; positivity
    simp only [time,rate,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    field_simp
  have he : a-b-k*rate j k ≤ k*rate j k := by
    apply le_of_mul_le_mul_left _ hp
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ht : (0:ℝ)<time j k N)
    rw [h]
    exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have eq : (k:ℝ)*rate j k + k*rate j k = 1 / (2*(j:ℝ)*k) := by
    simp only [rate,denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  linarith only [he,eq]

theorem regret (hl : E.Stable) (hj : 0 < j) (hk : 0 < E.labels.card)
    (hs : ∀ t ∈ E.labels, (E.arms t).card ≤ N^j) (hf : E.Fixed f)
    (hb : ∀ w, E.Good w → E.benchmark w f ≤ b) :
    E.played (run E j N) ≤ b + 1 / (2*(j:ℝ)*E.labels.card) :=
  payoff hj hk N ((Experts.cumulative E.start hl (interval hj hk).1.le (interval hj hk).2
    hf hb _).trans (Experts.initial_bound hf hs))

end MW
end DirectedSteiner.Rounding
