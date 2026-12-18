import DirectedSteiner.Models.Spectrum
import DirectedSteiner.Lower.Width

/-! Section 15. A block violation is a union of local events. Each
equation has zero violation mass and positivity on the block coordinates
makes the mass of the union zero as well. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity
open Lower

variable {I R : Type} [Fintype I] {d : ℕ}
    (A : R → Bits I) (b : R → ZMod 2)

def violated (J : Finset R) (x : Bits I) :=
  ∃ i ∈ J, (∑ j, A i j * x j) ≠ b i

private theorem zero_row {D : Bits I → ℝ} (hd : Density D d) (a : Bits I) (c : ZMod 2)
    (he : (∑ x, D x * chi a x) = sign c * (Fintype.card (Bits I) : ℝ)) :
    mass D (fun x => (∑ j, a j * x j) ≠ c) = 0 := by
  have hv (x : Bits I) : sign c * chi a x =
      if (∑ j, a j * x j) = c then 1 else -1 := by
    rw [chi,← sign_add,add_comm c]
    simp only [sign,add_eq_zero_iff_eq_neg,ZMod.neg_eq_self_mod_two]
  have h : 2 * mass D (fun x => (∑ j, a j * x j) ≠ c) =
      (∑ x, D x) - sign c * (∑ x, D x * chi a x) := by
    rw [mass,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm (sign c) (D x),hv]
    by_cases e : (∑ j, a j * x j) = c <;> simp [ind,e]
    ring
  rw [he,hd.norm] at h
  unfold sign at h
  split at h <;> linarith

private theorem zero_union {D : Bits I → ℝ} (hd : Density D d) {s : Finset I}
    (hs : s.card ≤ d/2) {P Q : Bits I → Prop} (hp : Reads s P) (hq : Reads s Q)
    (hp₀ : mass D P = 0) (hq₀ : mass D Q = 0) :
    Reads s (fun x => P x ∨ Q x) ∧ mass D (fun x => P x ∨ Q x) = 0 := by
  have hnonneg (F : Bits I → Prop) (h : Reads s F) : 0 ≤ mass D F :=
    hd.nonneg hs h.depends (fun x => by by_cases he : F x <;> simp [ind,he])
  have hu : Reads s (fun x => P x ∨ Q x) :=
    fun x y he => Or.imp (hp x y he) (hq x y he)
  have hi : Reads s (fun x => P x ∧ Q x) :=
    fun x y he h => ⟨hp x y he h.1,hq x y he h.2⟩
  have hm : mass D (fun x => P x ∨ Q x) + mass D (fun x => P x ∧ Q x) =
      mass D P + mass D Q := by
    unfold mass
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : P x <;> by_cases b : Q x <;> simp [ind,a,b]
  exact ⟨hu,le_antisymm (by linarith only [hm,hp₀,hq₀,hnonneg _ hi]) (hnonneg _ hu)⟩

theorem zero_block {D : Bits I → ℝ} (hd : Density D d) (J : Finset R)
    (s : Finset I) (hs : s.card ≤ d/2) (hl : ∀ i ∈ J, ∀ j ∉ s, A i j = 0)
    (he : ∀ i ∈ J, (∑ x, D x * chi (A i) x) = sign (b i) * (Fintype.card (Bits I) : ℝ)) :
    Reads s (violated A b J) ∧ mass D (violated A b J) = 0 := by
  induction J using Finset.induction_on with
  | empty => simp [Reads,violated,mass,ind]
  | @insert i J _ ih =>
    have hi : Reads s (fun x => (∑ j, A i j * x j) ≠ b i) := by
      intro x y hxy hn h
      apply hn
      refine Eq.trans (sum_congr rfl fun j _ => ?_) h
      by_cases hj : j ∈ s
      · rw [hxy j hj]
      · rw [hl i (mem_insert_self _ _) j hj,zero_mul,zero_mul]
    obtain ⟨hJ,h₀⟩ := ih (fun k hk => hl k (mem_insert_of_mem hk))
      (fun k hk => he k (mem_insert_of_mem hk))
    have hu : violated A b (insert i J) =
        fun x => (∑ j, A i j * x j) ≠ b i ∨ violated A b J x := by
      funext x
      simp [violated,or_and_right,exists_or]
    rw [hu]
    exact zero_union hd hs hi hJ (zero_row hd _ _ (he i (mem_insert_self _ _))) h₀

end DirectedSteiner.Models.Parity
