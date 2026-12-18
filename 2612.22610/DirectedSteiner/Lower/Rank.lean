import DirectedSteiner.Lower.Energy
import DirectedSteiner.Lower.Amplify
import DirectedSteiner.Lower.Matrix
import DirectedSteiner.Models.Spectrum

/-! Section 16. Quantitative lower bound for the actual normalized slack
matrix. Use disjoint blocks of m symbols. The free power k trades off
spectral amplification against random restriction error. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.RankBound
open Models

variable {n I : Type} [Fintype n] [Fintype I] {p d m N : ℕ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


omit [Fintype I] in
private theorem degree_sum {V : Type} [Fintype V] {f : V → Bits I → ℝ}
    (h : ∀ v, Degree d (f v)) : Degree d (fun y => ∑ v, f v y) := by
  generalize (univ : Finset V) = s
  induction s using Finset.induction_on with
  | empty => exact Degree.localFn ∅ (by simp) (fun _ _ _ => by simp)
  | @insert v s hv ih =>
    simp only [sum_insert hv]
    exact Degree.add (h v) ih

omit [Fintype I] in
private theorem degree_product {l : ℕ} {f g : Bits I → ℝ}
    (hf : Degree d f) (hg : Degree l g) : Degree (d+l) (fun y => f y * g y) := by
  induction hf with
  | @localFn f s hs hf =>
    induction hg with
    | @localFn g t ht hg =>
      apply Degree.localFn (s ∪ t) ((card_union_le _ _).trans (Nat.add_le_add hs ht))
      intro x y e
      dsimp only
      rw [hf x y (fun i hi => e i (mem_union_left _ hi)),
        hg x y (fun i hi => e i (mem_union_right _ hi))]
    | add _ _ h₁ h₂ =>
      simp only [Pi.add_apply,mul_add]
      exact Degree.add h₁ h₂
  | add _ _ h₁ h₂ =>
    simp only [Pi.add_apply,add_mul]
    exact Degree.add h₁ h₂

private theorem test_degree [DecidableEq n] (t : I × Fin m ↪ Fin N)
    (D : Bits I → ℝ) (A : (I → Fin m) → Mat n) (k : ℕ) (a b : n) :
    Degree (k * Fintype.card I)
      (fun y : Bits (Fin N) => (test A (fun j z => D (z ∘ pick t j)) y ^ k) a b) := by
  let H := test A (fun j (z : Bits (Fin N)) => D (z ∘ pick t j))
  have h (i j : n) : Degree (Fintype.card I) (fun y => H y i j) := by
    have loc (r : I → Fin m) : Degree (Fintype.card I)
        (fun y : Bits (Fin N) => -(D (y ∘ pick t r) * A r i j)) := by
      refine Degree.localFn (univ.image (pick t r)) (card_image_le.trans_eq (card_univ)) ?_
      intro x y e
      have : x ∘ pick t r = y ∘ pick t r := funext fun a =>
        e _ (mem_image_of_mem _ (mem_univ a))
      dsimp only
      rw [this]
    have const : Degree (Fintype.card I) (fun _ : Bits (Fin N) => (1 : Mat n) i j) :=
      Degree.localFn ∅ (by simp) (fun _ _ _ => rfl)
    have ee := Degree.add const (degree_sum loc)
    change Degree _ (fun y : Bits (Fin N) => (1 : Mat n) i j + ∑ r, -(D (y ∘ pick t r) * A r i j)) at ee
    simpa only [H,test,Matrix.sub_apply, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      sum_neg_distrib,sub_eq_add_neg] using ee
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero]
    exact Degree.localFn ∅ (by simp) (fun _ _ _ => rfl)
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply,Nat.succ_mul]
    exact degree_sum fun i => degree_product (ih a i) (h i b)

private theorem energy_pow [DecidableEq n] (H A : Mat n) (h : H.IsHermitian) (k : ℕ) :
    energy A (H^k) = (A * H^(2*k)).trace := by
  rw [energy,(isHermitian_iff_isSymm.mp (h.pow k)).eq,trace_mul_cycle,trace_mul_cycle,
    two_mul,pow_add,Matrix.mul_assoc]

theorem quantitative (S : Blocks I p d) (hp : 0 < p) (hc : ∀ x, 3 ≤ S.count x)
    (hm : 0 < m) (hN : Fintype.card I * m ≤ N) {Γ : ℝ} (hg : 2 ≤ Γ)
    (Δ : (I ↪ Fin N) → ℝ) (hΔ : ∀ e, 0 ≤ Δ e ∧ Δ e ≤ 1)
    (R : (I ↪ Fin N) → Mat n) (B : Bits (Fin N) → Mat n)
    (hr : ∀ e, (R e).PosSemidef) (hb : ∀ y, (B y).PosSemidef)
    (he : ∀ e y, (R e * B y).trace = S.slack Γ (Δ e) (y ∘ e)) (k : ℕ) :
    let u := Fintype.card I
    let α := 1 / (2 * p * (Γ-1) * (2:ℝ)^u)
    let h := d/2+1
    α^2 * (1+α/16)^(2*k) ≤ 100 * (Fintype.card n : ℝ) ∨
      α^2 * (m:ℝ)^h ≤ 65536 * (Fintype.card n : ℝ) * 2^u * ((k:ℝ)*u)^h := by
  intro u α h
  by_contra! hn
  obtain ⟨hs,ht⟩ := hn
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (I × Fin m) ≤ Fintype.card (Fin N) by simpa using hN)
  let U := (2:ℝ)^u
  have hU : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hU' : 0 < U := by linarith
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hΓ : 1 ≤ Γ-1 := by linarith
  have ha : 0 < α := by
    unfold α
    have : 0 < Γ-1 := by linarith
    positivity
  have ha' : α ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hΓ) hU)).trans_eq (one_div_one)
  let D (x : Bits I) := S.D x / U
  let J := I → Fin m
  let testD (j : J) (y : Bits (Fin N)) := D (y ∘ pick t j)
  have hd (j : J) (y : Bits (Fin N)) : |testD j y| ≤ 1 := by
    unfold testD D
    rw [abs_div,abs_of_pos hU', div_le_iff₀ hU',one_mul]
    exact S.density.bound _
  have corr (j : J) := S.correlation (pick t j) hp hg (hΔ (pick t j)).1 (hΔ (pick t j)).2 hc
  have hi (j : J) (y : Bits (Fin N)) : (R (pick t j) * B y).trace ≤ 1 := by
    rw [he]
    exact ((corr j).1 _).2
  have neg (j : J) : (∑ y, testD j y * (R (pick t j) * B y).trace) ≤
      -(2*α) * Fintype.card (Bits (Fin N)) := by
    have z := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Bits (Fin N)))).mp (corr j).2
    simp only [he,testD,D,div_mul_eq_mul_div,← Finset.sum_div]
    refine (div_le_div_of_nonneg_right z hU'.le).trans_eq ?_
    change _ = -(2 * (1 / (2 * (p:ℝ) * (Γ-1) * U))) * _
    have : 0 < Γ-1 := by linarith
    field_simp
  obtain ⟨A,hA,hsum,htrace,hH,gain⟩ :=
    amplify ha ha' hs testD hd (fun j => R (pick t j)) B (fun j => hr (pick t j)) hb hi neg
  let H := test A testD
  have deg : ∀ a b, Degree (k*u) (fun y => (H y ^ k) a b) := test_degree t D A k
  have small : 65536 * (Fintype.card n : ℝ) * 2^u * ((k*u:ℕ):ℝ)^h < α^2 * (m:ℝ)^h := by
    simpa only [Nat.cast_mul] using ht
  have tail := matrix_tail t hm S.density A hA hsum htrace (fun y => H y ^ k)
    deg ha ha' small
  have eq (y : Bits (Fin N)) :
      ((H y - 1) * H y ^ (2*k)).trace =
        -(∑ j, testD j y * energy (A j) (H y ^ k)) := by
    have hz : H y - 1 = -∑ j, testD j y • A j := by
      unfold H test
      rw [sub_right_comm,sub_self,zero_sub]
    simp only [hz,neg_mul,trace_neg,Matrix.sum_mul,trace_sum,Matrix.smul_mul,
      trace_smul,smul_eq_mul,energy_pow (H y) _ (hH y)]
  change α/8 * (∑ y, (H y ^ (2*k)).trace) < ∑ y, ((H y-1) * H y^(2*k)).trace at gain
  simp_rw [eq,sum_neg_distrib] at gain
  rw [sum_comm] at gain
  have eq1 (y : Bits (Fin N)) : energy 1 (H y ^ k) = (H y ^ (2*k)).trace := by
    rw [energy_pow _ _ (hH y), Matrix.one_mul]
  simp_rw [eq1,neg_mul] at tail
  have hde : (fun i j : Fin N => Classical.propDecidable (i = j)) = instDecidableEqFin N :=
    Subsingleton.elim _ _
  rw [hde] at tail
  exact (not_lt_of_ge tail) (lt_neg.mp gain)

end DirectedSteiner.Lower.RankBound
