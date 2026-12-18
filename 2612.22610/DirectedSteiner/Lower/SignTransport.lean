import DirectedSteiner.Lower.SignSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem transport {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) {D : ℕ}
    {θ : J → ZMod p} {μ : (J → Bool) → ZMod p} (h : Correlates θ d D μ) :
    ∃ (α : I → ZMod p) (ν : (I → Bool) → ZMod p), Correlates α d D ν := by
  let E := e.arrowCongr (Equiv.refl Bool)
  have hx (x : I → Bool) (i : I) : E x (e i) = x i := by
    simp [E,Equiv.arrowCongr_apply]
  have hf (x : I → Bool) : linearForm (θ ∘ e) x = linearForm θ (E x) := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [hx]
    rfl
  have hc (S : Finset I) (x : I → Bool) :
      (chi S x : ZMod p) = chi (S.map e.toEmbedding) (E x) := by
    simp only [chi,prod_map,Equiv.toEmbedding_apply,hx]
  refine ⟨θ ∘ e,μ ∘ E,fun x he => h.1 _ ((hf x).symm.trans he),?_,?_⟩
  · apply Eq.trans _ h.2.1
    exact Fintype.sum_equiv E _ _ (fun x => by rw [hf]; rfl)
  · intro S hS k hk
    apply Eq.trans _ (h.2.2 (S.map e.toEmbedding) (by rwa [card_map]) k hk)
    exact Fintype.sum_equiv E _ _ (fun x => by rw [hf,hc]; rfl)

private theorem sum_cube [inst : DecidableEq (Fin b ⊕ Fin b)] (f : (Fin b ⊕ Fin b → Bool) → ZMod p) :
    ∑ z, f z = ∑ x : Cube b, ∑ y : Cube b, f (Sum.elim x y) := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin b) (Fin b) Bool).symm
    _ _ (fun _ => rfl)

private theorem split_chi (S : Finset (Fin b ⊕ Fin b)) (x y : Cube b) :
    (chi S (Sum.elim x y) : ZMod p) =
      (parity S.toLeft x : ZMod p) * (parity S.toRight y : ZMod p) := by
  rw [chi,prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [parity,Int.cast_prod,Int.cast_ite,Int.cast_neg,Int.cast_one,sg,
    Sum.elim_inl,Sum.elim_inr]
  rfl

private theorem modulus_room (hn : 8 ≤ n) : 2*(4*n+1) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem get_correlation {I : Type} [Fintype I] (hI : Fintype.card I = 2*b)
    (hn : 8 ≤ n) (hp : GoodPrime n p) (hb : admissible n b) {D : ℕ} (hD : D < 4*n) :
    ∃ (θ : I → ZMod p) (μ : (I → Bool) → ZMod p), Correlates θ (b/128) D μ := by
  have hprime : Fact p.Prime := ⟨hp.1⟩
  have hm := (modulus_room hn).trans_lt hp.2.1
  have hbp : b < p := by have := hb.1; omega
  obtain ⟨w,hw⟩ := hp.2.2.2 b hb
  obtain ⟨μ,htop,hzero⟩ := joint_correlation hbp hm (Nat.div_le_self b 128) w hw
    (by omega : D+1 < 4*n+1)
  let e : I ≃ Fin b ⊕ Fin b := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,hI,two_mul])
  let ν := fun z : Fin b ⊕ Fin b → Bool =>
    μ (z ∘ Sum.inl) (z ∘ Sum.inr) * linearForm (theta w) z
  have he (x y : Cube b) : ν (Sum.elim x y) = μ x y * signal w x y := rfl
  apply transport e (θ:=theta w) (μ:=ν)
  refine ⟨fun x hx => by simp only [ν,hx,mul_zero],?_,?_⟩
  · apply (sum_cube (inst:=fun a b => Classical.propDecidable (a=b)) (fun x => ν x * linearForm (theta w) x ^ D)).trans
    apply Eq.trans _ htop
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [he,pow_succ]
    change μ x y * signal w x y * signal w x y ^ D = _
    ring
  · intro S hS k hk
    have hs : S.toLeft.card + S.toRight.card ≤ b/128 := by
      rw [card_toLeft_add_card_toRight]
      exact hS
    apply (sum_cube (inst:=fun a b => Classical.propDecidable (a=b)) (fun x => ν x * chi S x * linearForm (theta w) x ^ k)).trans
    apply Eq.trans _ (hzero S.toLeft S.toRight hs (k+1) (by omega))
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [he,split_chi,pow_succ]
    change μ x y * signal w x y * _ * signal w x y ^ k = _
    ring

end DirectedSteiner.Fixed.Odd.Construction
