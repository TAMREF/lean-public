import GroupSteiner.CompressedTour.Nets

/-! The admissible set depends on the parent. The code length does not.
Both admission tests reduce to comparisons on volumes and distances. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour.Space
open Search

variable {V : Type} [Fintype V] (X : Space V) (C : Layout) (d : ℕ)

def tiny (z : V) := X.ball z (C.rho d / 3)
def wide (z : V) := X.ball z (9*C.R (d+1))
def ratio (z : V) : ℝ := (X.wide C d z).card / ((X.tiny C d z).card:ℝ)
def bits (z : V) := C.P.p + ⌈lg (X.ratio C d z)⌉₊

def admissible (u : V) :=
  (X.net (C.rho d)).labels.filter (fun z => X.dist u z ≤ 4*C.R (d+1))

def shortLabels (u : V) (h : ℕ) := (X.admissible C d u).filter (fun z => X.bits C d z ≤ h)

theorem tiny_pos (z : V) : (0:ℝ) < (X.tiny C d z).card := by
  exact_mod_cast X.volume_pos z (div_nonneg (C.rho_nonneg d) (by norm_num : (0:ℝ) ≤ 3))

theorem wide_pos (z : V) : (0:ℝ) < (X.wide C d z).card := by
  exact_mod_cast X.volume_pos z (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (C.R_pos (d+1)).le)

theorem ratio_pos (z : V) : 0 < X.ratio C d z := div_pos (X.wide_pos C d z) (X.tiny_pos C d z)

theorem rho_next : C.rho d ≤ C.R (d+1) := (C.rho_le _).trans (C.R_mono (Nat.le_succ _))

theorem ratio_ge (z : V) : 1 ≤ X.ratio C d z := by
  rw [ratio,le_div_iff₀ (X.tiny_pos C d z),one_mul]
  exact_mod_cast card_le_card (X.ball_mono z (show C.rho d/3 ≤ 9*C.R (d+1) by
    linarith [rho_next C d,C.R_pos (d+1)]))

theorem test_bits (z : V) (l : ℕ) :
    X.bits C d z ≤ C.P.p + l ↔ (X.wide C d z).card ≤ 2^l * (X.tiny C d z).card := by
  rw [bits,Nat.add_le_add_iff_left,Nat.ceil_le,Real.logb_le_iff_le_rpow two_gt_one
    (X.ratio_pos C d z),Real.rpow_natCast,ratio,div_le_iff₀ (X.tiny_pos C d z)]
  norm_cast

theorem lower_bits (z : V) : C.P.p ≤ X.bits C d z := Nat.le_add_right ..

theorem upper_bits (hn : Fintype.card V ≤ C.n) (z : V) :
    X.bits C d z ≤ C.P.p+C.P.b := by
  rw [test_bits]
  have ht : 0 < (X.tiny C d z).card := by exact_mod_cast X.tiny_pos C d z
  exact (card_le_univ _).trans (hn.trans ((show C.n ≤ 2^C.P.b from
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans C.bits).trans
      (Nat.le_mul_of_pos_right _ ht)))

theorem rounded_mem {u v : V} (h : X.dist u (X.round C d v) ≤ 4*C.R (d+1)) :
    X.round C d v ∈ X.admissible C d u :=
  mem_filter.mpr ⟨(X.net_good (C.rho_nonneg d)).kept v (mem_univ _),h⟩

theorem packing {u : V} {s : Finset V} (hs : s ⊆ X.admissible C d u) {z : V} (hz : z ∈ s) :
    ∑ y ∈ s, (X.tiny C d y).card ≤ (X.wide C d z).card := by
  have hd : (s:Set V).PairwiseDisjoint (X.tiny C d) := by
    intro y hy w hw hne
    exact X.disjoint_balls (C.rho_nonneg d) (mem_filter.mp (hs hy)).1
      (mem_filter.mp (hs hw)).1 hne
  rw [← card_biUnion hd]
  apply card_le_card
  intro a ha
  obtain ⟨y,hy,hay⟩ := mem_biUnion.mp ha
  apply X.ball_subset _ hay
  have h₁ := (mem_filter.mp (hs hz)).2
  have h₂ := (mem_filter.mp (hs hy)).2
  rw [X.symm] at h₁
  linarith [rho_next C d,X.tri z u y,C.R_pos (d+1)]

theorem kraft_ratios {u : V} {s : Finset V} (hs : s ⊆ X.admissible C d u) :
    ∑ z ∈ s, 1 / X.ratio C d z ≤ 1 := by
  by_cases hn : s.Nonempty
  · let a := ∑ z ∈ s, ((X.tiny C d z).card:ℝ)
    have hp : 0 < a := sum_pos (fun z _ => X.tiny_pos C d z) hn
    calc
      _ ≤ ∑ z ∈ s, ((X.tiny C d z).card:ℝ) / a := by
        apply sum_le_sum
        intro z hz
        rw [ratio,one_div,inv_div]
        apply div_le_div_of_nonneg_left (X.tiny_pos C d z).le hp
        unfold a
        exact_mod_cast X.packing C d hs hz
      _ = 1 := by rw [← sum_div]; exact div_self hp.ne'
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem kraft_bits {u : V} {s : Finset V} (hs : s ⊆ X.admissible C d u) :
    ∑ z ∈ s, kraft (X.bits C d z) ≤ 1 := by
  apply le_trans _ (X.kraft_ratios C d hs)
  apply sum_le_sum
  intro z _
  apply one_div_le_one_div_of_le (X.ratio_pos C d z)
  have hc : (X.wide C d z).card ≤ 2^(X.bits C d z) * (X.tiny C d z).card :=
    (X.test_bits C d z _).mp (Nat.le_add_left _ _)
  rw [ratio,div_le_iff₀ (X.tiny_pos C d z)]
  exact_mod_cast hc

theorem short_card (u : V) (h : ℕ) : (X.shortLabels C d u h).card ≤ 2^h := by
  let s := X.shortLabels C d u h
  have h₀ : (s.card:ℝ) / (2:ℝ)^h ≤ 1 := by
    calc
      _ = ∑ _z ∈ s, 1/(2:ℝ)^h := by simp [div_eq_mul_inv]
      _ ≤ ∑ z ∈ s, kraft (X.bits C d z) := by
        apply sum_le_sum
        intro z hz
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hz).2)
      _ ≤ 1 := X.kraft_bits C d (filter_subset _ _)
  rw [div_le_iff₀ (by positivity),one_mul] at h₀
  exact_mod_cast h₀

end GroupSteiner.Tour.Space
