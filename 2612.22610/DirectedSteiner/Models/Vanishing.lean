import DirectedSteiner.Models.Simplex

/-! The two extension bounds give a uniform inequality on every vertex.
Linearity gives the same inequality on the full simplex. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Simplex

variable {E : Type} {F : Finset (Finset E)} {T : Finset E} {m d n : ℕ}
  {Γ : ℝ} {w : E → ℝ}

def ratio (Γ : ℝ) (m d : ℕ) :=
  Γ * m / (m + (1-1/Γ)*d)

theorem denom_pos (hΓ : 1 ≤ Γ) (hm : 0 < m) (d : ℕ) :
    0 < (m:ℝ) + (1-1/Γ)*d := by
  have hΓ' : 0 < Γ := by linarith
  have hn : 0 ≤ 1-1/Γ := sub_nonneg.mpr ((div_le_iff₀ hΓ').mpr (by linarith))
  positivity

theorem ratio_pos (hΓ : 1 ≤ Γ) (hm : 0 < m) (d : ℕ) : 0 < ratio Γ m d := by
  have hΓ' : 0 < Γ := by linarith
  exact div_pos (by positivity) (denom_pos hΓ hm d)

theorem saving (hΓ : 1 ≤ Γ) (hm : 0 < m) (d : ℕ) :
    ratio Γ m d ≤ Γ - (Γ-1)*d/(m+(d:ℝ)) := by
  have hΓ' : 0 < Γ := by linarith
  have hb := denom_pos hΓ hm d
  have hb' : (m:ℝ)+(1-1/Γ)*d ≤ m+(d:ℝ) :=
    add_le_add_right (mul_le_of_le_one_left (by positivity)
      (sub_le_self _ (by positivity))) _
  have h₁ : ratio Γ m d = Γ - (Γ-1)*d/(m+(1-1/Γ)*d) := by
    rw [ratio,div_eq_iff hb.ne',sub_mul,div_mul_cancel₀ _ hb.ne']
    field_simp
    ring
  rw [h₁]
  exact sub_le_sub_left (div_le_div_of_nonneg_left
    (mul_nonneg (by linarith) (by positivity)) hb hb') _

theorem strict (hΓ : 1 < Γ) (hm : 0 < m) (hd : 0 < d) : ratio Γ m d < Γ :=
  (saving hΓ.le hm d).trans_lt (sub_lt_self _ (div_pos
    (mul_pos (sub_pos.mpr hΓ) (by positivity)) (by positivity)))

/-- The intersection argument without selecting which bound is tight. -/
theorem extension_arithmetic {a s v : ℝ} (hΓ : 1 ≤ Γ) (hm : 0 < m)
    (hd : 0 < d) (hw : (d:ℝ) ≤ a) (hs : (d:ℝ) ≤ s)
    (h₁ : v ≤ a + Γ*(s-d)) (h₂ : v ≤ Γ*m) :
    v ≤ ratio Γ m d * (s/d*a) := by
  have hΓ' : 0 < Γ := by linarith
  have hb := denom_pos hΓ hm d
  have hfirst : v + (Γ-1)*d ≤ Γ*(s/d*a) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hs' : (d:ℝ) ≤ Γ*s := hs.trans
      (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hs) hΓ)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) d),
      mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hw)]
  have hn : 0 ≤ 1-1/Γ := sub_nonneg.mpr ((div_le_iff₀ hΓ').mpr (by linarith))
  have hother : v * ((1-1/Γ)*d) ≤ (m:ℝ)*((Γ-1)*d) := by
    apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (1-1/Γ)*d)).trans_eq
    field_simp
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ hb]
  nlinarith only [hother,mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg (α:=ℝ) m)]

def Minimum (F : Finset (Finset E)) (m : ℕ) :=
  (∃ T ∈ F, T.card = m) ∧ ∀ T ∈ F, m ≤ T.card

def Bounded (w : E → ℝ) (Γ : ℝ) := ∀ e, 1 ≤ w e ∧ w e ≤ Γ

def Lower (F : Finset (Finset E)) (w : E → ℝ) (L : ℝ) := ∀ T ∈ F, L ≤ value w T

theorem value_bounds (hw : Bounded w Γ) (S : Finset E) :
    (S.card:ℝ) ≤ value w S ∧ value w S ≤ Γ*S.card := by
  unfold value
  constructor
  · simpa using (sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (g:=w) (fun e _ => (hw e).1))
  · simpa [mul_comm] using (sum_le_sum (s:=S) (f:=w) (g:=fun _ => Γ) (fun e _ => (hw e).2))

theorem vertex_sound (hF : Minimum F m) (hΓ : 1 ≤ Γ) (hm : 0 < m)
    (hd : 0 < d) (hw : Bounded w Γ) {L : ℝ} (hl : Lower F w L)
    {j : Pair E} (hj : j ∈ pairs F d) : L ≤ ratio Γ m d * vertex d w j := by
  obtain ⟨T,hT,hJ,hcard,hs⟩ := mem_pairs.mp hj
  obtain ⟨M,hM,hM'⟩ := hF.1
  have hj' := card_le_card hJ
  apply extension_arithmetic hΓ hm hd
  · rw [← hcard]; exact (value_bounds hw j.1).1
  · rw [← hcard,← hs]; exact_mod_cast hj'
  · apply (hl T hT).trans
    have h := (value_bounds hw (T \ j.1)).2
    rw [card_sdiff_of_subset hJ,Nat.cast_sub hj',hs,hcard] at h
    have he : value w (T \ j.1) + value w j.1 = value w T := sum_sdiff hJ
    linarith
  · rw [← hM']
    exact (hl M hM).trans (value_bounds hw M).2

theorem lp_sound (hF : Minimum F m) (hΓ : 1 ≤ Γ) (hm : 0 < m)
    (hd : 0 < d) (hw : Bounded w Γ) {L : ℝ} (hl : Lower F w L)
    {x : Pair E → ℝ} (hx : feasible F d x) :
    L ≤ ratio Γ m d * objective F d w x := by
  calc
    _ = ∑ j ∈ pairs F d, x j * L := by rw [← sum_mul,hx.2,one_mul]
    _ ≤ _ := by
      rw [objective,mul_sum]
      apply sum_le_sum
      intro j hj
      rw [mul_left_comm (ratio Γ m d)]
      exact mul_le_mul_of_nonneg_left (vertex_sound hF hΓ hm hd hw hl hj) (hx.1 j hj)

/-- Proposition 'vanishing', LP part. The lower bound L may be instantiated
with the minimum itself. The representative is independent of every objective. -/
theorem vanishing [Fintype E] (hF : Minimum F m) (hn : ∀ T ∈ F, T.card < n)
    (he : Fintype.card E ≤ n^2) (hΓ : 1 ≤ Γ) (hd : 1 ≤ d) (hm : d ≤ m) :
    (pairs F d).card ≤ n^(2*d+1) ∧
    (∀ T ∈ F, feasible F d (represent d T) ∧
      ∀ w, objective F d w (represent d T) = value w T) ∧
    (∀ w, Bounded w Γ → ∀ L, Lower F w L → ∀ x, feasible F d x →
      L ≤ ratio Γ m d * objective F d w x) ∧
    ratio Γ m d ≤ Γ - (Γ-1)*d/(m+(d:ℝ)) := by
  have hm' : 0 < m := hd.trans hm
  exact ⟨polynomial_size d hn he,fun T ht =>
    ⟨represent_feasible ht (hm.trans (hF.2 T ht)),represent_exact ht hd (hm.trans (hF.2 T ht))⟩,
    fun _ hw _ hl _ hx => lp_sound hF hΓ hm' hd hw hl hx,saving hΓ hm' d⟩

end DirectedSteiner.Models.Simplex
