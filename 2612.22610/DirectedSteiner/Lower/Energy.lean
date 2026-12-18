import DirectedSteiner.Lower.Restriction
import DirectedSteiner.Lower.Slack
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Convert the Fourier loss into a trace estimate. -/

noncomputable section
open Finset Matrix
open scoped Classical MatrixOrder
namespace DirectedSteiner.Lower.RankBound
open Models

variable {n I X : Type} [Fintype n] [DecidableEq n] [Fintype I] [Fintype X] {m d L : ℕ} {α : ℝ}

def energy (A Z : Mat n) := (Zᵀ * A * Z).trace

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


private theorem young {x z u : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hu : |u| ≤ 1) :
    α * (u * z^2) ≤ α * (u * x^2) + α^2/32 * x^2 + 33*(x-z)^2 := by
  have h₁ : u * (z^2-x^2) ≤ |z^2-x^2| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu)
  have h₂ : α * |z^2-x^2| ≤ α^2/32 * x^2 + 33*(x-z)^2 := by
    rcases le_total 0 (z^2-x^2) with h|h
    · rw [abs_of_nonneg h]
      nlinarith only [sq_nonneg (α*x + 32*(x-z)),mul_nonneg (sub_nonneg.mpr hα') (sq_nonneg (x-z))]
    · rw [abs_of_nonpos h]
      nlinarith only [sq_nonneg (α*x - 32*(x-z)),mul_nonneg (add_nonneg hα.le zero_le_one) (sq_nonneg (x-z))]
  linarith only [(mul_le_mul_of_nonneg_left h₁ hα.le).trans h₂]

omit [DecidableEq n] in
private theorem root_factor (A : Mat n) (ha : A.PosSemidef) : ∃ C : Mat n, A = Cᵀ * C := by
  obtain ⟨C,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  exact ⟨C,by simpa [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h⟩

omit [DecidableEq n] in
private theorem norm_sum (Z : Mat n) : (Zᵀ * Z).trace = ∑ i, ∑ a, (Z a i)^2 := by
  simp [trace,diag_apply, Matrix.mul_apply,sq]

omit [DecidableEq n] in
private theorem root_energy (C Z : Mat n) :
    energy (Cᵀ * C) Z = ∑ i, ∑ a, ((C * Z) a i)^2 := by
  rw [← norm_sum,energy,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

omit [DecidableEq n] in
private theorem energy_pos (A Z : Mat n) (ha : A.PosSemidef) : 0 ≤ energy A Z := by
  obtain ⟨C,rfl⟩ := root_factor A ha
  rw [root_energy]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem energy_bound (A Z : Mat n) (ha : A.PosSemidef) :
    energy A Z ≤ A.trace * energy 1 Z := by
  obtain ⟨C,rfl⟩ := root_factor A ha
  rw [root_energy,energy,Matrix.mul_one,norm_sum,norm_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm (f:=fun k a => C a k ^ 2),Finset.sum_mul]
  exact sum_le_sum fun a _ => sum_mul_sq_le_sq_mul_sq univ (C a) (fun k => Z k i)

omit [Fintype I] [Fintype X] [DecidableEq n] in
private theorem lin_slice (e : I ↪ X) (G : Bits X → Mat n) (C : Mat n)
    (hg : ∀ a b, slice e d (fun y => G y a b)) (a i : n) :
    slice e d (fun y => (C * G y) a i) := by
  intro y
  simp only [Matrix.mul_apply]
  have mul_deg {f : Bits I → ℝ} (h : Degree (d/2) f) (c : ℝ) :
      Degree (d/2) (fun x => c * f x) := by
    induction h with
    | localFn s hs h =>
      exact Degree.localFn s hs fun x z he => congrArg (c * ·) (h x z he)
    | add u v hu hv =>
      simp only [Pi.add_apply,mul_add]
      exact Degree.add hu hv
  generalize (univ : Finset n) = s
  induction s using Finset.induction_on with
  | empty => exact Degree.localFn ∅ (by simp) (fun _ _ _ => by simp)
  | @insert k s hk ih =>
    simp only [sum_insert hk]
    exact Degree.add (mul_deg (hg k i y) (C a k)) ih

omit [DecidableEq n] in
private theorem compare_energy (F G : Mat n) {u : ℝ} (hu : |u| ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1) (A : Mat n) (ha : A.PosSemidef) :
    α * (u * energy A G) ≤
      α * (u * energy A F) + α^2/32 * energy A F + 33*energy A (F-G) := by
  obtain ⟨C,rfl⟩ := root_factor A ha
  simp only [root_energy,Matrix.mul_sub, Matrix.sub_apply,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => young hα hα' hu

omit [DecidableEq n] in
private theorem low_pos (e : I ↪ X) {D : Bits I → ℝ} (hd : Density D d)
    (A : Mat n) (ha : A.PosSemidef) (G : Bits X → Mat n)
    (hg : ∀ a b, slice e d (fun y => G y a b)) :
    0 ≤ ∑ y, D (y ∘ e) / (2:ℝ)^Fintype.card I * energy A (G y) := by
  obtain ⟨C,rfl⟩ := root_factor A ha
  simp only [root_energy,Finset.mul_sum,div_mul_eq_mul_div]
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun a _ => ?_
  rw [← Finset.sum_div]
  exact div_nonneg (slice_positive e hd (lin_slice e G C hg a i)) (by positivity)

private theorem matrix_project (t : I × Fin m ↪ X) (hm : 0 < m) (d : ℕ)
    (F : Bits X → Mat n) (hf : ∀ a b, Degree L (fun y => F y a b)) :
    ∃ G : (I → Fin m) → Bits X → Mat n,
      (∀ j a b, slice (pick t j) d (fun y => G j y a b)) ∧
      (m:ℝ)^(d/2+1) * (∑ j, ∑ y, energy 1 (F y - G j y)) ≤
        (Fintype.card (I → Fin m):ℝ) * 2^Fintype.card I * (L:ℝ)^(d/2+1) *
          ∑ y, energy 1 (F y) := by
  choose g hg h using fun a b => restrict_energy t hm d (hf a b)
  refine ⟨fun j y => Matrix.of fun a b => g a b j y,fun j a b => hg a b j, ?_⟩
  simp only [energy,Matrix.mul_one,norm_sum,Matrix.sub_apply,Matrix.of_apply]
  have swap (f : (I → Fin m) → Bits X → n → n → ℝ) :
      (∑ j, ∑ y, ∑ i, ∑ a, f j y i a) = ∑ i, ∑ a, ∑ j, ∑ y, f j y i a := by
    simp_rw [show ∀ j, (∑ y, ∑ i, ∑ a, f j y i a) = ∑ i, ∑ a, ∑ y, f j y i a from
      fun j => by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap, sum_comm (f:=fun y i => ∑ a, F y a i ^ 2)]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (f:=fun y a => F y a i ^ 2),Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun a _ => h a i

theorem matrix_tail (t : I × Fin m ↪ X) (hm : 0 < m)
    {D : Bits I → ℝ} (hd : Density D d)
    (A : (I → Fin m) → Mat n) (ha : ∀ j, (A j).PosSemidef)
    (hs : (1 - ∑ j, A j).PosSemidef)
    (ht : ∀ j, (Fintype.card (I → Fin m) : ℝ) * (A j).trace ≤ 2 * Fintype.card n)
    (F : Bits X → Mat n) (hf : ∀ a b, Degree L (fun y => F y a b))
    (hα : 0 < α) (hα' : α ≤ 1)
    (hsmall : 65536 * (Fintype.card n : ℝ) * 2^Fintype.card I * (L:ℝ)^(d/2+1) <
      α^2 * (m:ℝ)^(d/2+1)) :
    -(α/8) * (∑ y, energy 1 (F y)) ≤ ∑ j, ∑ y,
      D (y ∘ pick t j) / (2:ℝ)^Fintype.card I * energy (A j) (F y) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let J := I → Fin m
  let r := (Fintype.card n : ℝ)
  let M := (Fintype.card J : ℝ)
  let b := (m:ℝ)^(d/2+1)
  let c := (2:ℝ)^Fintype.card I * (L:ℝ)^(d/2+1)
  let U := (2:ℝ)^Fintype.card I
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 ≤ r := Nat.cast_nonneg _
  obtain ⟨G,hG,he⟩ := matrix_project t hm d F hf
  let T := ∑ y, energy 1 (F y)
  let err := ∑ j, ∑ y, energy 1 (F y - G j y)
  let W := ∑ j, ∑ y, energy (A j) (F y)
  let bad := ∑ j, ∑ y, energy (A j) (F y - G j y)
  have hT : 0 ≤ T := sum_nonneg fun _ _ => energy_pos _ _ PosSemidef.one
  have hW : W ≤ T := by
    unfold W T
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    have hh := energy_pos _ (F y) hs
    rw [energy,Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_nonneg] at hh
    simpa only [energy,Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum] using hh
  have hbad : M * bad ≤ 2*r * err := by
    unfold bad err
    simp only [Finset.mul_sum]
    refine sum_le_sum fun j _ => sum_le_sum fun y _ => ?_
    refine (mul_le_mul_of_nonneg_left (energy_bound _ _ (ha j)) hM.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht j) (energy_pos _ _ PosSemidef.one)
  have err_le : b * err ≤ M * c * T := by
    simpa only [b,c,err,M,J,T,←mul_assoc] using he
  have te : 65536*r*c ≤ α^2 * b := by
    simpa only [b,c,r,←mul_assoc] using hsmall.le
  have cheap : 32768*bad ≤ α^2 * T := by
    apply le_of_mul_le_mul_left _ (mul_pos hM hb)
    calc
      _ = (32768*b)*(M*bad) := by ring
      _ ≤ (32768*b)*(2*r*err) := mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = (65536*r)*(b*err) := by ring
      _ ≤ (65536*r)*(M*c*T) := mul_le_mul_of_nonneg_left err_le (by positivity)
      _ = M*(65536*r*c)*T := by ring
      _ ≤ M*(α^2*b)*T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left te hM.le) hT
      _ = _ := by ring
  let u (j : J) (y : Bits X) := D (y ∘ pick t j) / U
  have hu (j : J) (y : Bits X) : |u j y| ≤ 1 := by
    have hp : 0 < U := by unfold U; positivity
    unfold u
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact hd.bound _
  have hh : 0 ≤ α * (∑ j, ∑ y, u j y * energy (A j) (F y)) +
      α^2/32 * W + 33 * bad := by
    have hz : 0 ≤ α * (∑ j, ∑ y, u j y * energy (A j) (G j y)) :=
      mul_nonneg hα.le (sum_nonneg fun j _ => low_pos _ hd _ (ha j) _ (hG j))
    have comp := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun y _ =>
      compare_energy (F y) (G j y) (hu j y) hα hα' _ (ha j)
    simp only [sum_add_distrib,← Finset.mul_sum] at comp
    exact hz.trans comp
  change -(α/8) * T ≤ ∑ j, ∑ y, u j y * energy (A j) (F y)
  apply le_of_mul_le_mul_left _ hα
  linarith only [hh,cheap,mul_le_mul_of_nonneg_left hW (sq_nonneg α),
    mul_nonneg (sq_nonneg α) hT]

end DirectedSteiner.Lower.RankBound
