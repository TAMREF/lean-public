import GroupSteiner.CompressedTour.Packing

/-! The six-level overlap bound, before averaging the periodic schedule.
The end of the sum adjacent to single slots needs no lower volume bound. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

theorem six_drops (a : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ d, a d ≤ b) (D : ℕ) :
    ∑ d ∈ range D, (a d - if 6 ≤ d then a (d-6) else 0) ≤ 6*b := by
  rw [sum_sub_distrib]
  have aux (m : ℕ) (hm : m ≤ 6) :
      ∑ d ∈ range m, (if 6 ≤ d then a (d-6) else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [ite_eq_right (by omega)]
  by_cases hd : D ≤ 6
  · rw [aux D hd,sub_zero]
    apply (sum_le_sum (s:=range D) (g:=fun _ => b) (fun i _ => h i)).trans
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hb
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ D)
  have he : ∑ d ∈ range D, (if 6 ≤ d then a (d-6) else 0) = ∑ d ∈ range m, a d := by
    rw [hm,sum_range_add,aux 6 le_rfl,zero_add]
    simp
  rw [he,hm,add_comm 6 m,sum_range_add,add_sub_cancel_left]
  simpa using (sum_le_sum (s:=range 6) (f:=fun i => a (m+i)) (g:=fun _ => b) (fun i _ => h _))

namespace Layout
variable (C : Layout)

theorem scale_five (d : ℕ) :
    30*C.P.b*C.R (d+1) ≤ C.R (6+d) := by
  have hq := C.P.q_ge
  have he : 30 ≤ C.P.q^3 := le_trans (by decide : 30 ≤ 4^3) (Nat.pow_le_pow_left hq _)
  have hm : 30*C.P.b ≤ C.P.q^5 := by
    rw [show 5=3+2 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ he
  have hr : C.R (6+d) = (C.P.q:ℝ)^5*C.R (d+1) := by
    rw [show 6+d = 5+(d+1) by omega]
    simp only [R,span,pow_add,Nat.cast_mul,Nat.cast_pow]
  rw [hr]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (C.R_pos _).le

theorem central {d : ℕ} (hd : 6 ≤ d) : 10*C.R (d-6+1) ≤ C.rho d / 3 := by
  have hm := C.scale_five (d-6)
  rw [Nat.add_sub_of_le hd] at hm
  rw [rho,ite_eq_right (by omega),le_div_iff₀ (by norm_num),le_div_iff₀ C.b_pos]
  linarith only [hm]

end Layout

namespace Space
variable {V : Type} [Fintype V] (X : Space V) (C : Layout) (u : V)

def potential (d : ℕ) := lg ((X.ball u (10*C.R (d+1))).card:ℝ)
def code (d : ℕ) := X.bits C d (X.round C d u)

theorem potential_le (hn : Fintype.card V ≤ C.n) (d : ℕ) :
    X.potential C u d ≤ C.P.b := by
  have hp : 0 < (X.ball u (10*C.R (d+1))).card :=
    X.volume_pos u (mul_nonneg (by norm_num) (C.R_pos _).le)
  have he : (X.ball u (10*C.R (d+1))).card ≤ 2^C.P.b := (card_le_univ _).trans
    (hn.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans C.bits))
  exact (lg_mono (by exact_mod_cast hp)
    (b:=(2:ℝ)^C.P.b) (by exact_mod_cast he)).trans_eq (lg_pow_two _)

theorem code_le (d : ℕ) :
    (X.code C u d:ℝ) ≤ (C.P.p+1:ℝ) + (X.potential C u d -
      if 6 ≤ d then X.potential C u (d-6) else 0) := by
  let z := X.round C d u
  have h₁ : lg ((X.wide C d z).card:ℝ) ≤ X.potential C u d := by
    have hs : X.wide C d z ⊆ X.ball u (10*C.R (d+1)) := by
      apply X.ball_subset
      have := (X.round_close C d u).trans (rho_next C d)
      dsimp [z]
      linarith
    exact lg_mono (X.wide_pos C d z) (by exact_mod_cast card_le_card hs)
  have h₂ : (if 6 ≤ d then X.potential C u (d-6) else 0) ≤ lg ((X.tiny C d z).card:ℝ) := by
    split
    · rename_i hd
      have ht := (card_le_card (X.ball_mono u (C.central hd))).trans
        ((X.net_good (C.rho_nonneg d)).volume u (mem_univ _))
      have hp := X.volume_pos u
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (C.R_pos (d-6+1)).le)
      exact lg_mono (by exact_mod_cast hp) (by exact_mod_cast ht)
    · have hm : 0 < (X.tiny C d z).card := by exact_mod_cast X.tiny_pos C d z
      exact lg_nonneg (by exact_mod_cast (show 1 ≤ (X.tiny C d z).card from hm))
  have hr := Nat.ceil_lt_add_one (lg_nonneg (X.ratio_ge C d z))
  have he : lg (X.ratio C d z) = lg ((X.wide C d z).card:ℝ) - lg ((X.tiny C d z).card:ℝ) :=
    lg_div (X.wide_pos C d z).ne' (X.tiny_pos C d z).ne'
  change ((C.P.p+⌈lg (X.ratio C d z)⌉₊:ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  linarith only [hr,he,h₁,h₂]

theorem code_sum (hn : Fintype.card V ≤ C.n) :
    ∑ d ∈ range C.D, X.code C u d ≤ 9*C.P.b := by
  have he := sum_le_sum (s:=range C.D) (fun d _ => X.code_le C u d)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
  have hd : (C.D:ℝ) * C.P.p ≤ 2*C.P.b := by exact_mod_cast C.dp
  have hb : (C.D:ℝ) ≤ C.P.b := by exact_mod_cast C.depth
  have hy := six_drops (X.potential C u) (b:=(C.P.b:ℝ)) (by positivity)
    (X.potential_le C u hn) C.D
  have hr : ∑ d ∈ range C.D, (X.code C u d:ℝ) ≤ 9*C.P.b := by
    linarith only [hd,hb,he,hy]
  exact_mod_cast hr

end Space
end GroupSteiner.Tour
