import DirectedSteiner.Powers

/-! Monotone upper envelopes of log time and log twice the approximation
factor. Only the analysis consults these functions. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open Filter

structure Bounds where
  tau : ℕ → ℕ → ℝ
  lam : ℕ → ℕ → ℝ
  size : ∀ n k : ℕ, lg n ≤ tau n k
  one : ∀ n k, 1 ≤ lam n k
  time_mono : ∀ {n k m j}, n ≤ m → k ≤ j → tau n k ≤ tau m j
  ratio_mono : ∀ {n k m j}, n ≤ m → k ≤ j → lam n k ≤ lam m j

namespace Bounds
variable (B : Bounds)

def ratio (n k : ℕ) := two (B.lam n k) / 2

theorem ratio_pos (n k : ℕ) : 0 < B.ratio n k := half_pos (two_pos _)
theorem ratio_one (n k : ℕ) : 1 ≤ B.ratio n k := by
  have h := two_mono.monotone (B.one n k)
  rw [two_one] at h
  unfold ratio
  linarith

theorem ratio_gap {n k h u : ℕ}
    (hg : lg (3*((h:ℝ)+1)) + B.lam n k < u) :
    3*((h:ℝ)+1)*B.ratio n k < 2^u := by
  have he := two_mono hg
  rw [two_add,two_log (by positivity),two_nat] at he
  apply lt_of_le_of_lt _ he
  exact mul_le_mul_of_nonneg_left (half_le_self (two_nonneg _)) (by positivity)

def kmax (θ : ℝ) (x : ℕ) : ℕ := 2^⌈(x:ℝ)^θ⌉₊
def time (θ : ℝ) (x : ℕ) := B.tau (2^x) (kmax θ x)
def quality (θ : ℝ) (x : ℕ) := B.lam (2^x) (kmax θ x)

theorem pow_card {n x : ℕ} (hn : 0 < n) (hx : lg n ≤ x) : n ≤ 2^x := by
  have he := (le_two (by positivity : (0:ℝ) < n)).mpr hx
  rw [two_nat] at he
  exact_mod_cast he

theorem transfer {θ : ℝ} {n k x : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hn' : lg n ≤ x) (hk' : lg k ≤ (x:ℝ)^θ) :
    B.tau n k ≤ B.time θ x ∧ B.lam n k ≤ B.quality θ x := by
  have hv := pow_card hn hn'
  have hu := pow_card hk (hk'.trans (Nat.le_ceil _))
  exact ⟨B.time_mono hv hu,B.ratio_mono hv hu⟩

theorem time_lower (θ : ℝ) (x : ℕ) : (x:ℝ) ≤ B.time θ x := by
  have he := B.size (2^x) (kmax θ x)
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat,log_two] at he
  exact he

theorem monotone {θ : ℝ} (ht : 0 ≤ θ) : Monotone (B.quality θ) := by
  intro x y h
  apply B.ratio_mono (Nat.pow_le_pow_right (by decide) h)
  exact Nat.pow_le_pow_right (by decide) (Nat.ceil_mono
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) ht))

def Product (θ ε : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
  B.time θ x * B.quality θ x ≤ C*(x:ℝ)^(1+θ-ε)

def Fixed (γ η : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ n →
  B.tau n k ≤ C*(lg n)^(1+η) ∧ B.lam n k ≤ C*((lg n)^γ+lg (lg n))

end Bounds
end DirectedSteiner.Tradeoff
