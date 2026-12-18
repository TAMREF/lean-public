import DirectedSteiner.Lower.BoundedCosts

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

namespace Blocks
open Models

variable {I n E : Type} [Fintype I] [Fintype n] [AddCommGroup E] [Module ℝ E]
    {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m ρ : ℝ} {Γ : ℕ}

theorem integral_lower (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hc : ∀ x, 3 ≤ S.count x)
    (hN : Fintype.card I * (max 65536 ⌈2 * (p:ℝ) * (Γ-1) * 2^Fintype.card I⌉₊)^8 ≤ N)
    (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y : Bits (Fin N), Few P (S.negative (fun _ => y)) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C))
    (hΓ : 2 ≤ Γ) (hm : 0 ≤ m) (hr : 0 < ρ)
    (hgap : ρ*(p+2) ≤ Γ*m / (1 + 3*Γ*m/J))
    (Y : BoundedFormulation P.graph (Γ * Protocol.normalizer p F) ρ n E) :
    N^d ≤ (Fintype.card n + 1)^20 := by
  obtain ⟨L,b,R,hR⟩ := Y
  let bad (y : Bits (Fin N)) := S.negative (fun _ => y)
  let base (e : Protocol.Edge (S.Tuple N) Z F C) := P.graph.price (P.graph.rank e.1)
  let marked (y : Bits (Fin N)) (e : Protocol.Edge (S.Tuple N) Z F C) :=
    ∃ a : Protocol.Decision (S.Tuple N) Z, bad y a.1 a.2.2 ∧ Protocol.paid a = e
  let w (y : Bits (Fin N)) (e : Protocol.Edge (S.Tuple N) Z F C) :=
    (base e:ℝ) + ((Γ:ℝ)-1) * (if marked y e then (base e:ℝ) else 0)
  have allowed (y : Bits (Fin N)) (e : Protocol.Edge (S.Tuple N) Z F C) :
      ∃ j : ℕ, j ≤ Γ * Protocol.normalizer p F ∧ w y e = j := by
    have h : base e ≤ Protocol.normalizer p F := Protocol.price_bound H _
    by_cases he : marked y e
    · refine ⟨Γ * base e, Nat.mul_le_mul_left _ h, ?_⟩
      rw [Nat.cast_mul]
      dsimp only [w]
      rw [ite_eq_left he]
      ring
    · refine ⟨base e, h.trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
      simp [w,he]
  have total (y : Bits (Fin N)) (A : Finset (Protocol.Edge (S.Tuple N) Z F C)) :
      (∑ e ∈ A, w y e) = (Protocol.normalizer p F:ℝ) * cost P (bad y) Γ A := by
    have eq : A.filter (marked y) = (penalized (bad y) A).image Protocol.paid := by
      ext e
      constructor
      · intro hh
        obtain ⟨ha,a,he,rfl⟩ := mem_filter.mp hh
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨Protocol.mem_decisions.mpr ha,he⟩,rfl⟩
      · intro hh
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
        obtain ⟨hmem,hbad⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨Protocol.mem_decisions.mp hmem,a,hbad,rfl⟩
    have bill : ∑ e ∈ A.filter (marked y), (base e:ℝ) = (penalty (bad y) A:ℝ) := by
      rw [eq,← Nat.cast_sum,sum_image Protocol.paid_inj.injOn]
      unfold penalty
      apply congrArg Nat.cast
      exact sum_congr rfl fun a _ => Protocol.paid_price (P:=P) a
    have pos : (0:ℝ) < Protocol.normalizer p F := Nat.cast_pos.mpr H.positive
    unfold w cost
    rw [sum_add_distrib,← mul_sum,← sum_filter,bill,← Nat.cast_sum,mul_div_cancel₀ _ pos.ne']
    rfl
  choose f u rep bound using fun y => hR (w y) (allowed y)
  let scale := (Protocol.normalizer p F:ℝ)
  have hscale : 0 < scale := Nat.cast_pos.mpr H.positive
  have hΓ' : 2 ≤ (Γ:ℝ) := by exact_mod_cast hΓ
  refine S.formulation_lower hd hu hc hN H hw htp few hJ hk hΓ' hm hr hgap L b R
    (fun y => scale⁻¹ • f y) (fun y => scale⁻¹ * u y) ?_ ?_
  · intro A ht hs hmin
    have h := rep 0 A ht hs hmin
    refine ⟨h.1,h.2.1,?_⟩
    intro y
    rw [LinearMap.smul_apply,smul_eq_mul,← mul_add,(rep y A ht hs hmin).2.2,total]
    exact inv_mul_cancel_left₀ hscale.ne' _
  · intro y Z hz he q hq
    have h : scale * q ≤ ρ * (f y Z + u y) := by
      apply bound y Z hz he
      intro A hv hs
      rw [total]
      exact mul_le_mul_of_nonneg_left (hq _ hv hs) hscale.le
    rw [LinearMap.smul_apply,smul_eq_mul,← mul_add,mul_left_comm]
    exact (le_inv_mul_iff₀ hscale).mpr h

end Blocks
end DirectedSteiner.Lower
