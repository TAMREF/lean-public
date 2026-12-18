import DirectedSteiner.Lower.PublicPolynomial
import DirectedSteiner.Lower.FlatCancel
import DirectedSteiner.Lower.WalshSigns

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {I L : Type} [Fintype I] [Fact p.Prime]

private theorem expose_sum (θ : I → ZMod p) (u σ : I → Bool)
    (pad : I → L → ZMod p) (c : L → Bool) (l : L) :
    (∑ i, θ i * sg (σ i) * expose u pad c i l) =
      linearForm θ (flips u σ) * bitVal (c l) + ∑ i, θ i * sg (σ i) * pad i l := by
  have hf : linearForm θ (flips u σ) = ∑ i, θ i * (sg (u i) * sg (σ i)) := by
    change (∑ i, θ i * sg (xor (u i) (σ i))) = _
    simp only [sg_flips]
  rw [hf,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold expose
  ring

private theorem flip_sum (S : Finset I) (σ : I → Bool) (f : (I → Bool) → ZMod p) :
    (∑ u, chi S u * f (flips u σ)) = chi S σ * ∑ u, chi S u * f u := by
  rw [mul_sum]
  refine Fintype.sum_equiv (flipPerm σ) _ _ fun u => ?_
  change _ = chi S σ * (chi S (flips u σ) * f (flips u σ))
  rw [chi_flips,← mul_assoc,mul_left_comm (chi S σ) (chi S u),chi_sq,mul_one]

theorem pub_high {θ : I → ZMod p} {μ : (I → Bool) → ZMod p}
    (hμ : Correlates θ d (m+2*d) μ) {q : ℕ → (ZMod p)[X]} (hq : Corrections q)
    (h2 : (2:ZMod p) ≠ 0) (t : Fin m → L) (c : L → Bool) (pad : I → L → ZMod p)
    {S : Finset I} (hS : (Sᶜ).card ≤ d) :
    walsh (fun u => pub q θ μ d t u (expose u pad c)) S =
      if S = univ then ∏ i, bitVal (c (t i)) else 0 := by
  let β := fun (σ : I → Bool) (k : Fin m) => ∑ i, θ i * sg (σ i) * pad i (t k)
  let f := fun (σ u : I → Bool) => μ u * scaled q m d (linearForm θ u)
    (fun k => linearForm θ u * bitVal (c (t k)) + β σ k)
  let top := ∏ i, bitVal (c (t i)) (K:=ZMod p)
  let z := ∑ u, μ u * chi Sᶜ u * linearForm θ u ^ (m+2*d)
  have hsum (σ : I → Bool) : (∑ u, chi Sᶜ u * f σ (flips u σ)) =
      chi Sᶜ σ * (top * z) := by
    rw [flip_sum]
    apply congrArg (chi Sᶜ σ * ·)
    apply Eq.trans _ (flat_cancel hμ hq (fun i => c (t i)) (β σ) hS)
    exact sum_congr rfl fun u _ => by unfold f; ring
  have hex : (∑ u, chi S u * pub q θ μ d t u (expose u pad c)) =
      (∑ σ, (chi Sᶜ σ : ZMod p)) * (top * z) := by
    calc
      _ = ∑ u, ∑ σ, chi Sᶜ u * f σ (flips u σ) := by
        refine sum_congr rfl fun u _ => ?_
        rw [pub,← mul_assoc,chi_top,mul_sum]
        simp only [f,β,expose_sum]
      _ = _ := by rw [sum_comm]; simp only [hsum,sum_mul]
  rw [walsh,hex,chi_sum h2]
  simp only [compl_eq_empty_iff]
  split
  · rename_i hs
    have hz : z = 1 := by
      simpa [z,hs,chi] using hμ.2.1
    rw [hz,mul_one,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ h2),one_mul]
  · rw [zero_mul,mul_zero]

end DirectedSteiner.Fixed.Odd.Construction
