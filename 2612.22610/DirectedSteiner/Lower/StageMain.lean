import DirectedSteiner.Lower.StageLow
import DirectedSteiner.Lower.StageArith
import DirectedSteiner.Lower.SignTransport
import DirectedSteiner.Lower.PublicHigh
import DirectedSteiner.Lower.PublicDegree
import DirectedSteiner.Lower.FlatCorrections
import DirectedSteiner.Lower.StageLinear

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {A L L' : Type} [Fact p.Prime] {k : ℕ}

theorem reduce_stage (hn : 8 ≤ n) (hp : GoodPrime n p)
    {c : L → A → Bool} {g : L' → A → Bool} {pad : Fin n → L → A → ZMod p}
    (hc : ∀ l, gens (ZMod p) c l ∈ degSpace (gens (ZMod p) g) 1)
    (hv : ∀ i l, pad i l ∈ degSpace (gens (ZMod p) g) 1)
    {f : Cube n × A → ZMod p} (hf : f ∈ rest n p c k) :
    reduces c g pad (smaller n k) f := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : 2 < p := lt_of_le_of_lt (by
      exact le_trans (by decide : 2 ≤ 2^8) (Nat.pow_le_pow_right (by decide) hn)) hp.2.1
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) h)
  refine reduce_all hc ?_ hf
  intro S hs hk m hm t
  have hsn : S.card ≤ n := by simpa using card_le_univ S
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (show 2*(S.card/2) ≤ S.card by omega)
  let d := S.card/2/128
  obtain ⟨θ,μ,hμ⟩ := get_correlation ((Fintype.card_coe U).trans hu) hn hp
    (large_admissible hn hs hsn) (show m+2*d < 4*n by unfold d; omega)
  obtain ⟨q,hq⟩ := flat_corrections (ZMod p)
  let B (a : A) (u : U → Bool) :=
    pub q θ μ d t u (expose u (fun i l => pad i.val l a) (fun l => c l a))
  let sub (u : Cube n) (i : U) := u i.val
  let low (R : Finset U) := (Rᶜ).card > d
  let z (R : Finset U) (x : Cube n × A) : ZMod p :=
    chi (S \ U) x.1 * (chi R (sub x.1) * walsh (B x.2) R)
  refine ⟨fun u v => chi (S \ U) u * pub q θ μ d t (sub u) (fun i => v i.val),
    -(∑ R ∈ univ.filter low, z R), ?_, ?_⟩
  · apply Submodule.neg_mem
    refine Submodule.sum_mem _ fun R hR => ?_
    exact lift_low hU hu (R:=R) (mem_filter.mp hR).2 hk hm
      (pub_degree θ μ hq d t hc (fun i l => hv i.val l) R)
  intro u a
  change chi S u * (∏ i, gens (ZMod p) c (t i) a) =
    chi (S \ U) u * B a (sub u) + (-(∑ R ∈ univ.filter low, z R)) (u,a)
  have hw : ∑ R, z R (u,a) = chi (S \ U) u * B a (sub u) := by
    unfold z
    rw [← mul_sum, walsh_inversion h2]
  have hnot : ¬ low univ := by unfold low; rw [card_compl,card_univ]; omega
  have top (R : Finset U) (hR : ¬ low R) :
      walsh (B a) R = if R = univ then ∏ i, gens (ZMod p) c (t i) a else 0 := by
    unfold low at hR
    rw [card_compl] at hR
    have H := pub_high hμ hq h2 t (fun l => c l a) (fun i l => pad i.val l a)
      (S:=R) (by rw [@card_compl U (fun a b => Classical.propDecidable (a=b)) _ R]; exact not_lt.mp hR)
    change walsh (B a) R = _ at H
    rw [H]
    split <;> rfl
  have ht : ∑ R ∈ univ.filter (fun R => ¬ low R), z R (u,a) =
      chi S u * (∏ i, gens (ZMod p) c (t i) a) := by
    rw [sum_eq_single_of_mem univ (mem_filter.mpr ⟨mem_univ _,hnot⟩)]
    · unfold z
      rw [top _ hnot, ite_eq_left rfl, chi_split hU, mul_assoc]
    · intro R hR hne
      unfold z
      rw [top _ (mem_filter.mp hR).2, ite_eq_right hne, mul_zero, mul_zero]
  rw [← hw, ← sum_filter_add_sum_filter_not univ low, ht, Pi.neg_apply, Finset.sum_apply]
  ring

end DirectedSteiner.Fixed.Odd.Construction
