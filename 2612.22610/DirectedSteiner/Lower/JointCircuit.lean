import DirectedSteiner.Lower.Joint
import DirectedSteiner.Lower.ParityStrategy

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models Models.Parity.Sparse Geometry

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem circuit_exponent {M W L a q d : ℕ}
    (ha : 4 ≤ a) (hl : 1000 ≤ L) (hq : q ≤ 4*scale a*d)
    (hm : M ≤ (2^L)^((3*a+1)*201)) (hw : 2^((L/1000)*d) < W) :
    M^(6*q) ≤ W^(100000000*a*scale a) := by
  have hround : L ≤ 2000*(L/1000) := by omega
  have size : L * ((3*a+1)*201) * (6*q) ≤ (L/1000*d) * (100000000*a*scale a) := by
    calc
      _ ≤ (2000*(L/1000)) * ((4*a)*201) * (6*(4*scale a*d)) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul hround (Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul_left _ hq)
      _ = (L/1000*d) * (38592000*a*scale a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  apply (Nat.pow_le_pow_left hm (6*q)).trans
  apply le_trans _ (Nat.pow_le_pow_left hw.le _)
  rw [← pow_mul,← pow_mul,← pow_mul,← Nat.mul_assoc L]
  exact Nat.pow_le_pow_right (by decide) size

private theorem discount_margin {ξ f γ m p J : ℝ} (hu : ξ ≤ 1/2)
    (hg : 0 < γ) (hgf : γ ≤ f) (hm : 0 < m) (hJ : 0 < J)
    (hgap : (1-ξ)*f*(p+2) ≤ f*m / (1+3*f*m/J)) :
    (1-ξ)*γ*(p+1) < γ*m / (1+3*γ*m/J) := by
  have hf := hg.trans_le hgf
  have hx : 0 < 1-ξ := by linarith
  rw [mul_comm (1-ξ) f,mul_assoc f,mul_div_assoc] at hgap
  rw [mul_comm (1-ξ) γ,mul_assoc γ,mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ hg
  apply (mul_lt_mul_of_pos_left (by linarith : p+1 < p+2) hx).trans_le
  apply (le_of_mul_le_mul_left hgap hf).trans
  exact div_le_div_of_nonneg_left hm.le (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgf (by norm_num)) hm.le) hJ.le) _)

private theorem optional_margin {p U : ℕ} {ρ : ℝ} (hp : 16 ≤ p) (hf : 2 ≤ fuel U)
    (h : fuel U*p^2 ≤ 2^U) (hρ : ρ ≤ (fuel U:ℝ)/2) :
    ρ*((p:ℝ)+1) < 2^U/3 := by
  have hp' : (16:ℝ) ≤ p := by exact_mod_cast hp
  have hf' : 0 < (fuel U:ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmall : ((p:ℝ)+1)/2 < (p:ℝ)^2/3 := by nlinarith
  calc
    _ ≤ (fuel U:ℝ)/2*((p:ℝ)+1) := mul_le_mul_of_nonneg_right hρ (by positivity)
    _ = (fuel U:ℝ)*(((p:ℝ)+1)/2) := by ring
    _ < (fuel U:ℝ)*((p:ℝ)^2/3) := mul_lt_mul_of_pos_left hsmall hf'
    _ = (fuel U:ℝ)*(p:ℝ)^2/3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem joint_circuit {q d a L U Ht : ℕ} {I Z F C B : Type}
    [Fintype I] [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    (S : Blocks I (6*q) d) {P : Protocol (S.Tuple (2^L)) Z F C B}
    {ε m ξ : ℝ} (ha : 4 ≤ a) (hu : ξ ≤ 1/2) (hp : 16 ≤ 6*q)
    (hU : 16 * SAT.bits (6*q) ≤ U) (hL : 6*q*U*256 ≤ L)
    (hd : 1 ≤ d) (hd' : d ≤ Fintype.card I) (hlin : q ≤ 4*scale a*d)
    (hi : Fintype.card I ≤ 6*q) (hc : ∀ x, 3 ≤ S.count x)
    (H : P.Laws ε (1/2^U)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y, Few P (S.negative y) (2^U) m)
    (hk : (2:ℝ)^U ≤ Fintype.card (Terminal (6*q) F C))
    (ht : Fintype.card (Terminal (6*q) F C) ≤ 2^Ht)
    (hsize : Fintype.card P.UnitNode ≤ (2^L)^((3*a+1)*201))
    (hm : 0 < m) (hf : 2 ≤ fuel U) (hf' : fuel U*(6*q)^2 ≤ 2^U)
    (hgap : (1-ξ)*fuel U*((↑(6*q:ℕ):ℝ)+2) ≤
        fuel U*m / (1+3*(fuel U:ℝ)*m/2^U))
    (price : ∀ Γ : ℕ, 2 ≤ Γ → Γ ≤ fuel U →
      ∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        (HasFormulation P.unitGraph Γ ((1-ξ)*Γ) r E ∨
         HasLinearFormulation P.unitGraph Γ ((1-ξ)*Γ) r E) →
        (Fintype.card P.UnitNode)^(6*q) ≤ (Fintype.card r)^(100000000*a*scale a)) :
    Joint ξ (6*q) L U (100000000*a*scale a) Ht := by
  have hp' : 0 < 6*q := by omega
  have hu' : 32 ≤ U := by have := SAT.bits_lower hp'; omega
  have hwidth : 1000*(6*q) ≤ L := by
    have := Nat.mul_le_mul_left (6*q) hu'
    omega
  have hl : 1000 ≤ L := by omega
  have hv : Fintype.card I ≤ 2^(L/1000) :=
    hi.trans ((by omega : 6*q ≤ L/1000).trans Nat.lt_two_pow_self.le)
  have hn : Fintype.card P.UnitNode ≤ (2^L)^(100000000*a*scale a) := by
    apply hsize.trans
    exact Nat.pow_le_pow_right (by positivity)
      ((by omega : (3*a+1)*201 ≤ 100000000*a).trans
        (Nat.le_mul_of_pos_right _ (by unfold scale; positivity)))
  have lower (W : Type) [Fintype W] (G : Circuit (S.Tuple (2^L)) W)
      (hP : ∀ x, G.accepts (S.positive x)) (hQ : ∀ y, ¬ G.accepts (S.negative y)) :
      (Fintype.card P.UnitNode)^(6*q) ≤ (Fintype.card W)^(100000000*a*scale a) :=
    circuit_exponent ha hl hlin hsize (S.lifted hp' hd hd' hl hv G hP hQ)
  obtain ⟨O,hO,hspan,hopt⟩ := S.optional_separates H hw few (by positivity) hk hm
  refine ⟨P.UnitNode, Terminal (6*q) F C, inferInstance, inferInstance, P.unitGraph,
    P.scale*(6*q+1), O, S.alphabet_lower H (fun x => (by decide : 0 < 3).trans_le (hc x)),
    hn, H.terminals, ht, Ports.degree P.graph, P.unit_feasible,
    Nat.mul_pos (Protocol.scale_pos H) (Nat.succ_pos _), hO, ?_, ?_, ?_⟩
  · intro t
    apply (hspan t).mono
    intro z hz
    simp only [mem_sdiff] at hz ⊢
    exact hz
  · intro Γ hΓ hΓ'
    refine ⟨price Γ hΓ hΓ',?_⟩
    intro W _ D hD
    have hγ : 1 ≤ (Γ:ℝ) := by exact_mod_cast (by omega : 1 ≤ Γ)
    have hγ' : (Γ:ℝ) ≤ fuel U := by exact_mod_cast hΓ'
    have margin := discount_margin hu (zero_lt_one.trans_le hγ) hγ' hm (by positivity) hgap
    obtain ⟨G,hP,hQ⟩ := S.discount_separates H hw htp few (by positivity) hk hγ hm.le margin D hD
    exact lower W G hP hQ
  · intro ρ _ hρ W _ D hD
    obtain ⟨G,hP,hQ⟩ := hopt ρ (optional_margin hp hf hf' hρ) W D hD
    exact lower W G hP hQ

end DirectedSteiner.Lower.Blocks
