import DirectedSteiner.Models.Witness
import DirectedSteiner.Models.Pseudo
import DirectedSteiner.Models.Violation
import DirectedSteiner.Lower.Circuits

/-! Section 15. Given the row expansion, choose the right sides and
construct the signed density simultaneously for all blocks. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity
open Lower
open Lower.Blocks

variable {I : Type} [Fintype I] {p b k d a : ℕ}

set_option maxHeartbeats 1200000

theorem right_sides (A : Fin p × Fin b → Bits I) (ha : a ≤ p)
    (h : Fintype.card I + p < a*b) :
    ∃ r : Fin p × Fin b → ZMod 2, ∀ x : Bits I,
      (univ.filter fun i : Fin p => ∀ j : Fin b, (∑ l, A (i,j) l * x l) = r (i,j)).card < a := by
  let sets := (univ : Finset (Fin p)).powersetCard a
  let matchOn (x : Bits I) (S : Finset (Fin p)) :=
    univ.filter fun r : Bits (Fin p × Fin b) =>
      ∀ i ∈ S, ∀ j, (∑ l, A (i,j) l * x l) = r (i,j)
  have fixed (x : Bits I) (S : Finset (Fin p)) (hS : S ∈ sets) :
      (matchOn x S).card ≤ 2^((p-a)*b) := by
    let rest (r : Bits (Fin p × Fin b)) : Bits (↥(Sᶜ) × Fin b) :=
      fun z => r (z.1.val,z.2)
    have hc : (univ : Finset (Bits (↥(Sᶜ) × Fin b))).card = 2^((p-a)*b) := by
      rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_coe,
        card_compl, (mem_powersetCard.mp hS).2, Fintype.card_fin, Fintype.card_fin]
    rw [← hc]
    apply card_le_card_of_injOn rest (fun _ _ => mem_univ _)
    intro r hr t ht he
    funext ⟨i,j⟩
    by_cases hi : i ∈ S
    · exact ((mem_filter.mp hr).2 i hi j).symm.trans ((mem_filter.mp ht).2 i hi j)
    · exact congrFun he (⟨i,mem_compl.mpr hi⟩,j)
  let bad (x : Bits I) := sets.biUnion (matchOn x)
  have count (x : Bits I) : (bad x).card ≤ 2^p * 2^((p-a)*b) := by
    refine (card_biUnion_le_card_mul sets (matchOn x) _ (fixed x)).trans ?_
    apply Nat.mul_le_mul_right
    unfold sets
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow p a
  by_contra! hn
  have cover : (univ : Finset (Bits (Fin p × Fin b))) ⊆ univ.biUnion bad := by
    intro r _
    obtain ⟨x,hx⟩ := hn r
    obtain ⟨S,hs,he⟩ := exists_subset_card_eq hx
    refine mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨S,
      mem_powersetCard.mpr ⟨subset_univ _,he⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    exact fun i hi => (mem_filter.mp (hs hi)).2
  have hb := (card_le_card cover).trans
    (card_biUnion_le_card_mul univ bad _ (fun x _ => count x))
  simp only [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_prod,
    Fintype.card_fin, ← pow_add] at hb
  exact hb.not_gt (Nat.pow_lt_pow_right (by decide) (by
    have he : (p-a)*b + a*b = p*b := by rw [← Nat.add_mul, Nat.sub_add_cancel ha]
    omega))

theorem system (A : Fin p × Fin b → Bits I) (H : Spread A k d)
    (s : Fin p → Finset I) (hs : ∀ i, (s i).card ≤ d/2)
    (hl : ∀ i j l, l ∉ s i → A (i,j) l = 0)
    (hk : 0 < k) (ha : a ≤ p) (h : Fintype.card I + p < a*b) :
    ∃ (r : Fin p × Fin b → ZMod 2) (S : Blocks I p d),
      S.vars = s ∧ S.D = density (coeff A r k) ∧
      (∀ i x, S.bad i x ↔ ∃ j, (∑ l, A (i,j) l * x l) ≠ r (i,j)) ∧
      (∀ x, p < S.count x + a) ∧
      ∀ T : Finset (Fin p × Fin b), T.card ≤ k →
        (∑ x, S.D x * chi (∑ i ∈ T, A i) x) =
          sign (∑ i ∈ T, r i) * (Fintype.card (Bits I) : ℝ) := by
  obtain ⟨r,hr⟩ := right_sides A ha h
  let D := density (coeff A r k)
  have hz : coeff A r k 0 = 1 := by
    simpa [sign] using prescribed r H (T:=∅) (by simp)
  have hc (v : Bits I) : |coeff A r k v| ≤ 1 := by
    unfold coeff sign
    split_ifs <;> simp
  have hd : Density D d := positive _ hz hc (closed r H)
  have hm (T : Finset (Fin p × Fin b)) (hT : T.card ≤ k) :
      (∑ x, D x * chi (∑ i ∈ T, A i) x) =
        sign (∑ i ∈ T, r i) * (Fintype.card (Bits I) : ℝ) := by
    unfold D
    rw [moment, prescribed r H hT]
  let J (i : Fin p) := univ.image (fun j : Fin b => (i,j))
  have he (i : Fin p) : Reads (s i) (violated A r (J i)) ∧
      mass D (violated A r (J i)) = 0 := by
    apply zero_block A r hd _ _ (hs i)
    · intro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact hl i j
    · intro e _
      simpa only [sum_singleton] using hm {e} (by rw [card_singleton]; exact hk)
  let S : Blocks I p d := ⟨D, hd, fun i => violated A r (J i), s,
    fun i => (he i).1, hs, fun i => (he i).2⟩
  have test (i : Fin p) (x : Bits I) :
      S.bad i x ↔ ∃ j, (∑ l, A (i,j) l * x l) ≠ r (i,j) := by
    change violated A r (J i) x ↔ _
    simp [violated,J]
  refine ⟨r, S, rfl, rfl, test, ?_, hm⟩
  intro x
  have count := card_filter_add_card_filter_not (s:=univ) (fun i => S.bad i x)
  rw [card_univ,Fintype.card_fin] at count
  have few : (univ.filter fun i => ¬ S.bad i x).card < a := by
    simpa only [test,not_exists,not_not] using hr x
  unfold Blocks.count
  omega

end DirectedSteiner.Models.Parity
