import DirectedSteiner.Lower.PrizeTransfer
import DirectedSteiner.Lower.ExactPrize
import DirectedSteiner.Lower.RelaxedPrize

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def trade (k j : ℕ) : ℝ :=
  (j:ℝ)^2 * (⌈(k:ℝ)^((j:ℝ)⁻¹)⌉₊ : ℝ)

omit [Fintype V] in
private theorem improve {p : V → ℝ} {B C b d : ℝ} {Y : Arcs V}
    (hp : ∀ t ∈ G.terminals, 0 ≤ p t) (h : guarantee G c p B C b Y) (hd : b ≤ d) :
    guarantee G c p B C d Y := by
  have hy : 0 ≤ value G p Y := sum_nonneg fun t ht => hp t (mem_filter.mp ht).1
  exact ⟨h.1,h.2.1,fun A ha hc => (h.2.2 A ha hc).trans (mul_le_mul_of_nonneg_right hd hy)⟩

private theorem ratio_one (k j : ℕ) : 1 ≤ ratio k j := by
  have h : 0 ≤ priceFactor k j := by unfold priceFactor; positivity
  unfold ratio
  linarith

theorem ratio_bound {k : ℕ} (hj : 0 < j) (hk : 1 ≤ k) :
    2 * ratio k j ≤ 516 * trade k j := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let b := (⌈(k:ℝ)^((j:ℝ)⁻¹)⌉₊ : ℝ)
  have hb : 1 ≤ b := (Real.one_le_rpow hk' (by positivity : 0 ≤ (j:ℝ)⁻¹)).trans
    (Nat.le_ceil _)
  have hi : (inner k j 0 : ℝ) ≤ 2*b := by
    rw [inner,scale_zero,Nat.cast_max,Nat.cast_ofNat]
    change max 2 b ≤ _
    exact max_le (by linarith) (by linarith)
  have he : 1 ≤ (j:ℝ)^2 * b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj') hb
  unfold ratio priceFactor
  change _ ≤ 516 * ((j:ℝ)^2*b)
  calc
    _ ≤ 2 * (2 + 8 * (8 * (2*(j:ℝ)) * j * (2*b))) := by
      have := hb.trans' (by norm_num : (0:ℝ) ≤ 1)
      gcongr
      linarith
    _ ≤ _ := by linarith

theorem exact_budget {p : V → ℝ} {k B : ℕ} (hj : 0 < j) (hk : 1 ≤ k)
    (hn : G.terminals.card ≤ k) (hp : ∀ t ∈ G.terminals, 0 ≤ p t)
    (hi : ∀ e ∈ G.arcs, ∃ n : ℕ, c.val e = n) :
    guarantee G c p B B (516 * trade k j * ((Nat.log 2 B : ℝ) + 2))
      (search G c p k j B B (exactScales B)) := by
  have h : 1 ≤ ((Nat.log 2 B : ℝ)+2) := by
    have := Nat.cast_nonneg (α:=ℝ) (Nat.log 2 B)
    linarith
  apply improve hp (search_transfer hp hn (by positivity) le_rfl
    (one_le_mul_of_one_le_of_one_le h (ratio_one k j)) (exact_options hj hn hi))
  calc
    _ = 2 * ratio k j * ((Nat.log 2 B : ℝ)+2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_bound hj hk) (by positivity)

theorem relaxed_budget {p : V → ℝ} {k : ℕ} {B ε : ℝ} (hj : 0 < j) (hk : 1 ≤ k)
    (hn : G.terminals.card ≤ k) (hp : ∀ t ∈ G.terminals, 0 ≤ p t)
    (hb : 0 ≤ B) (he : 0 < ε) (hu : ε ≤ 1) (c : Cost V) :
    guarantee G c p B ((1+ε)*B) (516 * trade k j / ε)
      (search G c p k j B ((1+ε)*B) (relaxedScales B ε)) := by
  have h : 1 ≤ ratio k j / ε := (le_div_iff₀ he).mpr (by simpa using hu.trans (ratio_one k j))
  have hh : B ≤ (1+ε)*B := by nlinarith
  apply improve hp (search_transfer hp hn hb hh h (relaxed_options hj hn hb he hu c))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ratio_bound hj hk) he.le

end DirectedSteiner.Rounding.Prize
