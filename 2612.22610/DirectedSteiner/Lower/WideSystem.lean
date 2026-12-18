import DirectedSteiner.Lower.WideRows

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity.Wide
open Lower

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

variable {p b a q k t l : ℕ}

private theorem pick_sides {I : Type} [Fintype I] (A : Fin p × Fin b → Bits I) (ha : a ≤ p)
    (hl : p ≤ 2^l) (h : Fintype.card I + l*a < a*b) :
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
  have count (x : Bits I) : (bad x).card ≤ 2^(l*a) * 2^((p-a)*b) := by
    refine (card_biUnion_le_card_mul sets (matchOn x) _ (fixed x)).trans ?_
    apply Nat.mul_le_mul_right
    unfold sets
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    rw [pow_mul]
    exact (Nat.choose_le_pow p a).trans (Nat.pow_le_pow_left hl a)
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


private theorem make_system {I : Type} [Fintype I] (A : Fin p × Fin b → Bits I)
    (H : Spread A k k) (s : Fin p → Finset I) (hs : ∀ i, (s i).card ≤ k/2)
    (hl : ∀ i j v, v ∉ s i → A (i,j) v = 0)
    (hk : 0 < k) (ha : a ≤ p) (hp : p ≤ 2^l) (h : Fintype.card I + l*a < a*b) :
    ∃ S : Blocks I p k, S.vars = s ∧ ∀ x, p < S.count x + a := by
  obtain ⟨r,hr⟩ := pick_sides A ha hp h
  let D := density (coeff A r k)
  have hz : coeff A r k 0 = 1 := by
    simpa [sign] using prescribed r H (T:=∅) (by simp)
  have hc (v : Bits I) : |coeff A r k v| ≤ 1 := by
    unfold coeff sign
    split_ifs <;> simp
  have hd : Density D k := positive _ hz hc (closed r H)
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
  let S : Blocks I p k := ⟨D, hd, fun i => violated A r (J i), s,
    fun i => (he i).1, hs, fun i => (he i).2⟩
  have test (i : Fin p) (x : Bits I) :
      S.bad i x ↔ ∃ j, (∑ l, A (i,j) l * x l) ≠ r (i,j) := by
    change violated A r (J i) x ↔ _
    simp [violated,J]
  refine ⟨S, rfl, ?_⟩
  intro x
  have count := card_filter_add_card_filter_not (s:=univ) (fun i => S.bad i x)
  rw [card_univ,Fintype.card_fin] at count
  have few : (univ.filter fun i => ¬ S.bad i x).card < a := by
    simpa only [test,not_exists,not_not] using hr x
  unfold Blocks.count
  omega

theorem wide_system (ha : 0 < a) (hq : 0 < q) (hk : 2*k ≤ q) (hk' : 0 < k)
    (hfit : 4*(p*b)*(128*k)^a ≤ q^a) (hs : 8*a*b ≤ k)
    (ht : t ≤ p) (hl : p ≤ 2^l) (hr : 4*a*q + l*t < t*b) :
    ∃ S : Blocks (Var a q) p k,
      (∀ i, (S.vars i).card ≤ 4*a*b) ∧ (∀ x, p < S.count x + t) := by
  obtain ⟨π,hrow,H⟩ := wide_rows ha hq hk hfit
  let supp (i : Row p b) := univ.filter fun v => rows π i v ≠ 0
  let s (i : Fin p) := univ.biUnion fun j => supp (i,j)
  have hsmall (i : Fin p) : (s i).card ≤ 4*a*b := by
    have h := card_biUnion_le_card_mul univ (fun j => supp (i,j)) (4*a)
      (fun j _ => hrow (i,j))
    simpa only [card_univ,Fintype.card_fin,Nat.mul_comm b] using h
  have hzero (i : Fin p) (j : Fin b) (v : Var a q) (hv : v ∉ s i) :
      rows π (i,j) v = 0 := by
    by_contra hn
    exact hv (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  have hsize (i : Fin p) : (s i).card ≤ k/2 := by
    apply (hsmall i).trans
    rw [Nat.mul_assoc 4]
    rw [Nat.mul_assoc 8] at hs
    omega
  obtain ⟨S,hvars,hcount⟩ := make_system (rows π) H s hsize hzero hk' ht hl
    (by rw [Fintype.card_fin]; exact hr)
  refine ⟨S,?_,hcount⟩
  rw [hvars]
  exact hsmall

end DirectedSteiner.Models.Parity.Wide
