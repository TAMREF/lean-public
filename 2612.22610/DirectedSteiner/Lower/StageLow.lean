import DirectedSteiner.Lower.StageSpaces

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {A L L' : Type} [Fact p.Prime]

theorem lift_low {S U : Finset (Fin n)} (hU : U ⊆ S) (hcard : U.card = 2*(S.card/2))
    {R : Finset U} (hR : (Rᶜ).card > S.card/2/128)
    {k : ℕ} (hk : S.card ≤ k) (hm : m ≤ 3*n-2*S.card)
    {g : L' → A → Bool} {h : A → ZMod p}
    (hh : h ∈ degSpace (gens (ZMod p) g) (m+2*(S.card/2/128))) :
    (fun x : Cube n × A => chi (S \ U) x.1 *
      (chi R (fun i => x.1 i.val) * h x.2)) ∈ rest n p g (smaller n k) := by
  let e : U ↪ Fin n := Function.Embedding.subtype (fun i => i ∈ U)
  have hd : Disjoint (S \ U) (R.map e) := by
    apply disjoint_left.mpr
    intro i hi hm
    obtain ⟨j,_,rfl⟩ := mem_map.mp hm
    exact (mem_sdiff.mp hi).2 j.property
  let B := (S \ U) ∪ R.map e
  have hc : B.card = S.card - U.card + R.card := by
    unfold B
    rw [card_union_of_disjoint hd,card_sdiff_of_subset hU,card_map]
  have hn : S.card ≤ n := by simpa using card_le_univ S
  rw [card_compl,Fintype.card_coe] at hR
  have hsize : B.card ≤ smaller n k := le_max_of_le_right (by omega)
  have hdeg : m + 2*(S.card/2/128) ≤ 3*n - 2*B.card := by omega
  apply Submodule.subset_span
  refine ⟨B,hsize,h,deg_mono hdeg hh,?_⟩
  funext x
  unfold atom chi B
  rw [prod_union hd,prod_map,mul_assoc]
  rfl

theorem chi_split {S U : Finset (Fin n)} (hU : U ⊆ S) (u : Cube n) :
    chi (K:=ZMod p) S u = chi (S \ U) u * chi (univ : Finset U) (fun i => u i.val) := by
  unfold chi
  rw [prod_coe_sort U (fun i => sg (K:=ZMod p) (u i)),prod_sdiff hU]

end DirectedSteiner.Fixed.Odd.Construction
