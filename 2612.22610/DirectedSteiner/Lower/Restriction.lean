import DirectedSteiner.Models.Spectrum
import Mathlib.Data.Fintype.Pi

/-! Fourier projection for disjoint sets of symbols. Choose one position
in each set, independently. Drop characters that hit more than d/2
chosen positions. The total squared loss is bounded by a union bound. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.RankBound
open Models Models.Parity

variable {I X : Type} [Fintype I] [Fintype X] {m d L : ℕ}

def pick (t : I × Fin m ↪ X) (j : I → Fin m) : I ↪ X :=
  ⟨fun i => t (i,j i), fun _ _ h => congrArg Prod.fst (t.injective h)⟩

def shifted (e : I ↪ X) (y : Bits X) (x : Bits I) : Bits X :=
  y + Function.extend e (x - y ∘ e) 0

def slice (e : I ↪ X) (d : ℕ) (g : Bits X → ℝ) :=
  ∀ y, Degree (d/2) (fun x => g (shifted e y x))

set_option maxHeartbeats 2000000

private theorem hits (t : I × Fin m ↪ X) (v : Low X L) (h : ℕ) :
    m^h * (univ.filter fun j : I → Fin m => h ≤ weight (v.val ∘ pick t j)).card ≤
      Fintype.card (I → Fin m) * 2^Fintype.card I * L^h := by
  let sets := (univ : Finset I).powersetCard h
  let hit (i : I) := univ.filter fun a : Fin m => v.val (t (i,a)) ≠ 0
  have bound (i : I) : (hit i).card ≤ L := by
    refine le_trans ?_ v.property
    apply card_le_card_of_injOn (fun a => t (i,a))
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd (t.injective he)
  let event (S : Finset I) := Fintype.piFinset fun i => if i ∈ S then hit i else univ
  have count (S : Finset I) (hS : S ∈ sets) :
      m^h * (event S).card ≤ Fintype.card (I → Fin m) * L^h := by
    have eq := (mem_powersetCard.mp hS).2
    rw [← eq, Fintype.card_fun,Fintype.card_fin]
    unfold event
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_univ,Fintype.card_fin,prod_ite,
      filter_mem_eq_inter,univ_inter,prod_const]
    have split : S.card + (univ.filter fun i => i ∉ S).card = Fintype.card I := by
      simpa [filter_mem_eq_inter] using
        (card_filter_add_card_filter_not (s:=univ) (fun i => i ∈ S))
    calc
      _ ≤ m^S.card * (L^S.card * m^(univ.filter fun i => i ∉ S).card) := by
        gcongr
        rw [← prod_const]
        exact prod_le_prod fun _ _ => bound _
      _ = _ := by rw [← split, pow_add]; ring
  have cover : (univ.filter fun j : I → Fin m => h ≤ weight (v.val ∘ pick t j)) ⊆
      sets.biUnion event := by
    intro j hj
    obtain ⟨S,hS,he⟩ := exists_subset_card_eq (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,he⟩,
      Fintype.mem_piFinset.mpr fun i => by
        split
        · rename_i hi
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hS hi)).2⟩
        · exact mem_univ _⟩
  calc
    _ ≤ m^h * ∑ S ∈ sets, (event S).card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ _S ∈ sets, Fintype.card (I → Fin m) * L^h := by
      rw [mul_sum]
      exact sum_le_sum count
    _ ≤ _ := by
      have hs : sets.card ≤ 2^Fintype.card I := by
        have sub : sets ⊆ (univ : Finset I).powerset :=
          fun _ he => mem_powerset.mpr (mem_powersetCard.mp he).1
        simpa using card_le_card sub
      rw [sum_const,smul_eq_mul,mul_left_comm,mul_assoc]
      gcongr

private theorem parseval (c : Low X L → ℝ) (s : Finset (Low X L)) :
    (∑ y, (∑ v ∈ s, c v * chi v.val y)^2) =
      ∑ v ∈ s, c v ^ 2 * (Fintype.card (Bits X):ℝ) := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm]
  rw [sum_eq_single_of_mem v hv]
  · simp_rw [mul_mul_mul_comm (c v) _ (c v),← Finset.mul_sum,orthogonal,ite_true]
  · intro w _ hw
    have hn : v.val ≠ w.val := fun e => hw (Subtype.ext e.symm)
    simp_rw [mul_mul_mul_comm (c v) _ (c w),← Finset.mul_sum,orthogonal,ite_eq_right hn,mul_zero]

private theorem good_char (e : I ↪ X) (v : Bits X) (c : ℝ) (h : weight (v ∘ e) ≤ d/2) :
    slice e d (fun y => c * chi v y) := by
  intro y
  apply Degree.localFn _ h
  intro x z hx
  apply congrArg (fun a => c * sign a)
  apply sum_congr rfl
  intro i _
  by_cases hv : v i = 0
  · simp [hv]
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := hi
    have ha := hx a (mem_filter.mpr ⟨mem_univ _,hv⟩)
    simp [shifted,e.injective.extend_apply,ha]
  · simp [shifted,Function.extend_apply' _ _ _ hi]

omit [Fintype I] [Fintype X] in
private theorem slice_sum {V : Type} (s : Finset V) (f : V → Bits X → ℝ) (e : I ↪ X)
    (h : ∀ v ∈ s, slice e d (f v)) : slice e d (fun y => ∑ v ∈ s, f v y) := by
  induction s using Finset.induction_on with
  | empty =>
    intro y
    exact Degree.localFn ∅ (by simp) (fun _ _ _ => by simp)
  | @insert a s ha ih =>
    intro y
    simp only [sum_insert ha]
    exact Degree.add (h a (mem_insert_self ..) y)
      (ih (fun v hv => h v (mem_insert_of_mem hv)) y)

theorem restrict_energy (t : I × Fin m ↪ X) (hm : 0 < m) (d : ℕ)
    {f : Bits X → ℝ} (hf : Degree L f) :
    ∃ g : (I → Fin m) → Bits X → ℝ, (∀ j, slice (pick t j) d (g j)) ∧
      (m:ℝ)^(d/2+1) * (∑ j, ∑ y, (f y - g j y)^2) ≤
        (Fintype.card (I → Fin m):ℝ) * 2^Fintype.card I * (L:ℝ)^(d/2+1) *
          ∑ y, (f y)^2 := by
  have _ := hm
  obtain ⟨c,hc⟩ := expansion hf
  let hit (j : I → Fin m) (v : Low X L) := d/2+1 ≤ weight (v.val ∘ pick t j)
  let g (j : I → Fin m) (y : Bits X) :=
    ∑ v ∈ univ.filter (fun v => ¬hit j v), c v * chi v.val y
  refine ⟨g, fun j => slice_sum _ (fun v y => c v * chi v.val y) _ ?_,?_⟩
  · intro v hv
    exact good_char _ _ _ (Nat.le_of_not_gt (mem_filter.mp hv).2)
  have diff (j : I → Fin m) (y : Bits X) :
      f y - g j y = ∑ v ∈ univ.filter (hit j), c v * chi v.val y := by
    rw [sub_eq_iff_eq_add,hc]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [diff,parseval,hc,parseval]
  simp_rw [sum_filter]
  rw [sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hits t v (d/2+1)

theorem slice_positive (e : I ↪ X) {D : Bits I → ℝ} (hd : Density D d)
    {g : Bits X → ℝ} (hg : slice e d g) :
    0 ≤ ∑ y, D (y ∘ e) * g y ^ 2 := by
  let f (y : Bits X) := D (y ∘ e) * g y ^ 2
  have pos (y : Bits X) : 0 ≤ ∑ x : Bits I, f (y + Function.extend e x 0) := by
    refine (hd.square _ (hg y)).trans_eq ?_
    refine Fintype.sum_equiv (Equiv.subRight (y ∘ e)) _ _ fun x => ?_
    change _ = f (shifted e y x)
    have eq : shifted e y x ∘ e = x := by
      funext i
      simp [shifted,e.injective.extend_apply]
    simp only [f,eq]
  have z := sum_nonneg (s:=univ) (fun y _ => pos y)
  rw [sum_comm] at z
  simp_rw [show ∀ x : Bits I, (∑ y : Bits X, f (y + Function.extend e x 0)) = ∑ y, f y from
    fun x => Equiv.sum_comp (Equiv.addRight (Function.extend e x 0)) f,
    sum_const,card_univ,nsmul_eq_mul] at z
  exact nonneg_of_mul_nonneg_right z (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(0 : Bits I)⟩))

end DirectedSteiner.Lower.RankBound
