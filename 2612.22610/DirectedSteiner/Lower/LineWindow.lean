import DirectedSteiner.Lower.LineFit
import DirectedSteiner.Fixed.LineCode
import DirectedSteiner.Fixed.ShortReader
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

private theorem window_width {C p g L : ℕ} (hC : 64 ≤ C) (hp : 2 ≤ p)
    (hg : 256 ≤ g) (hg' : 2*g ≤ p) (hl : (C:ℝ)*p*g*lg p ≤ L) :
    let U := L / (p*g)
    16*SAT.bits p ≤ U ∧ p*U*g ≤ L ∧ p*p*L ≤ 2^(4*SAT.bits p)*U ∧
      L ≤ 16*(U/4)*p*g := by
  intro U
  have hp' : 0 < p := by omega
  have hg₀ : 0 < g := by omega
  have hpg : 0 < p*g := by positivity
  have hU : 16*SAT.bits p ≤ U := by
    apply (Nat.le_div_iff_mul_le hpg).mpr
    have h : 64*lg p ≤ (C:ℝ)*lg p := by
      have hlog := Encoding.log_one (by exact_mod_cast hp : (2:ℝ) ≤ p)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by linarith)
    have h' : 16*(SAT.bits p:ℝ) ≤ (C:ℝ)*lg p := by linarith only [h,SAT.bits_log hp]
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    exact (mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ p*g)).trans
      (by convert hl using 1; ring)
  have hU' : 32 ≤ U := by have := SAT.bits_lower hp'; omega
  have hu : p*U*g ≤ L := by
    rw [mul_right_comm]
    exact Nat.mul_div_le L (p*g)
  have hL : L ≤ 2*U*(p*g) := by
    have h : L < (U+1)*(p*g) := (Nat.div_lt_iff_lt_mul hpg).mp (Nat.lt_succ_self U)
    exact h.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨hU,hu,?_,?_⟩
  · have hpu : L ≤ p*p*U := by
      calc
        _ ≤ 2*U*(p*g) := hL
        _ = p*(2*g)*U := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg')
    apply (Nat.mul_le_mul_left _ hpu).trans
    rw [show p*p*(p*p*U) = p^4*U by ring,mul_comm 4, pow_mul]
    have hp₂ : p ≤ 2^SAT.bits p := (by omega : p ≤ 4*p).trans (SAT.order_lower p)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp₂ 4)
  · rw [mul_assoc _ p g]
    exact hL.trans (Nat.mul_le_mul_right _ (by omega))

private theorem window_price {p L k C g U N Γ : ℕ}
    (hp : 0 < p) (hg : 0 < g) (hc : 0 < C) (hk : 16*k ≤ C)
    (hL : L ≤ 16*(U/4)*p*g) (hn : N ≤ (2^L)^k) (hΓ : Γ^(C*p*g) ≤ N) :
    (Γ:ℝ) ≤ (Geometry.fuel U:ℝ) := by
  have h : L*k ≤ U/4*(C*p*g) := by
    calc
      _ ≤ 16*(U/4)*p*g*k := Nat.mul_le_mul_right _ hL
      _ = U/4*(16*k*p*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
  apply Nat.cast_le.mpr
  apply (Nat.pow_le_pow_iff_left (by positivity : C*p*g ≠ 0)).mp
  apply hΓ.trans (hn.trans _)
  rw [Geometry.fuel,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

private theorem window_field {d U : ℕ} (hU : 0 < U) :
    let l := SAT.bits ((2*d+1)*U)
    ∃ (K : Type) (k : Field K) (f : Fintype K),
      letI : Field K := k
      letI : Fintype K := f
      Fintype.card K = 2^l ∧ Nonempty (ZMod 2 →+* K) ∧
        Nonempty (K ↪ Fixed.Vec Fixed.Bit l) ∧
        Nonempty (Fixed.Code K (d*2) U (4*((d*2+1)*U))) := by
  intro l
  have hl : 0 < l := (by decide : 0 < 2).trans_le (SAT.bits_lower (by positivity))
  let K := GaloisField 2 l
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2^l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 l hl.ne'
  refine ⟨K,inferInstance,inferInstance,hK,⟨algebraMap (ZMod 2) K⟩,?_,?_⟩
  · apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,hK]
  · apply Fixed.line_code hU
    rw [hK,mul_comm d]
    exact SAT.order_lower _

private theorem entry_card (V T : Type) [Fintype V] [Fintype T] [DecidableEq V] :
    Fintype.card (Fixed.Binary.Entry V T) ≤ 2^(1+Fintype.card V+Fintype.card T) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_fun,ZMod.card,pow_add,pow_add,pow_one,mul_assoc]

theorem line_window {ξ : ℝ} (hx : 0 < ξ) (hu : ξ < 1/2) :
    ∃ (A : ℝ) (C : ℕ), 0 < A ∧ 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ L : ℕ, let p := 6*q
               let g := lineLoss A p
               SAT.bits L ≤ 2^(Nat.sqrt (Nat.sqrt (SAT.bits p))) →
               (C:ℝ)*p*g*lg p ≤ L →
               ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
                 letI : Fintype X := fx
                 letI : Fintype T := ft
                 2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^C ∧
                 (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
                 ∀ Γ : ℕ, 2 ≤ Γ → Γ^(C*p*g) ≤ Fintype.card X →
                 ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
                   (HasFormulation G Γ ((1-ξ)*Γ) n E ∨ HasLinearFormulation G Γ ((1-ξ)*Γ) n E) →
                   (Fintype.card X)^p ≤ (Fintype.card n)^C := by
  obtain ⟨B,hB,reader⟩ := Fixed.Binary.Design.short_reader
  obtain ⟨A,hA,fit⟩ := line_fit hB
  obtain ⟨a,ha⟩ := exists_nat_gt (2/(ξ/2))
  have ha' : 2 ≤ (ξ/2) * a := ((div_lt_iff₀' (half_pos hx)).mp ha).le
  have ha4 : 4 ≤ a := by
    have : 4 ≤ (a:ℝ) := by linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg a)]
    exact_mod_cast this
  let k := 10000000*a*Models.Parity.Sparse.scale a
  let C := 64 + 16*k
  have hc : 0 < C := by unfold C; omega
  have hk : 16*k ≤ C := by unfold C; omega
  have hkc : k ≤ C := by omega
  have ht : Tendsto (fun q : ℕ => 6*q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q (by decide : 0 < 6)) tendsto_id
  refine ⟨A,C,hA,hc,?_⟩
  filter_upwards [coded_graph hx hu.le ha4 ha',ht.eventually fit,eventually_ge_atTop (1:ℕ)]
    with q graph small hq L p g hL hl
  have hp : 2 ≤ p := by unfold p; omega
  have hp' : 0 < p := by omega
  have hL₀ : SAT.bits 1 ≤ 2^(Nat.sqrt (Nat.sqrt (SAT.bits p))) := by
    have hr : 1 ≤ Nat.sqrt (Nat.sqrt (SAT.bits p)) :=
      Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by have := SAT.bits_lower hp'; omega))
    exact (by decide : SAT.bits 1 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hr)
  have ⟨hg,hgp⟩ := (small 1 hL₀ 1 (by decide) le_rfl 0 (by rw [Nat.cast_zero]; exact two_nonneg _)).2
  have hg' : 0 < g := by apply lt_of_lt_of_le (by decide : 0 < 256) hg
  let U := L / (p*g)
  obtain ⟨hU,hub,hslots,hwidth⟩ :=
    window_width (C:=C) (p:=p) (g:=g) (by unfold C; omega) hp hg hgp hl
  have hu' : 0 < U := lt_of_lt_of_le (Nat.mul_pos (by decide)
    ((by decide : 0 < 2).trans_le (SAT.bits_lower hp'))) hU
  have hU' : U ≤ L := Nat.div_le_self _ _
  let d := 4*SAT.bits p
  let μ := 4*(2*d+1)
  let l := SAT.bits ((2*d+1)*U)
  let M := (2^l)^d*l
  have hl₂ : 2 ≤ l := SAT.bits_lower (by positivity)
  obtain ⟨K,kf,fk,hK,⟨f⟩,⟨E⟩,⟨D⟩⟩ := window_field (d:=d) hu'
  have hK' : 2*(d*2) ≤ Fintype.card K := by
    rw [hK]
    apply le_trans _ (SAT.order_lower ((2*d+1)*U))
    apply le_trans _ (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right (2*d+1) hu'))
    omega
  let J := Fixed.Index K d l
  have hJ : Fintype.card J = M := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,hK]
  have hJ' : 2 ≤ Fintype.card J := by
    rw [hJ]
    exact hl₂.trans (Nat.le_mul_of_pos_left l (by positivity))
  obtain ⟨V,T,fv,ft,dv,_,_,_,hreader,_,R,_⟩ := reader J hJ'
  let z := 1+Fintype.card V+Fintype.card T
  rw [hJ] at hreader
  have hloss : Fixed.loss d l μ z ≤ g := (small L hL U hu' hU' z hreader).1
  have hm : 4*((d*2+1)*U) ≤ μ*U := by unfold μ; exact le_of_eq (by ring)
  have hcost : p*U*Fixed.loss d l μ z ≤ L :=
    (Nat.mul_le_mul_left _ hloss).trans hub
  have hbound : p*U*256 ≤ L := (Nat.mul_le_mul_left _ hg).trans hub
  obtain ⟨X,Y,fx,fy,G,hx₀,hx₁,hdeg,hspan,hform⟩ :=
    graph L U hU hbound K (Fixed.Binary.Entry V T) (Fixed.Binary.Output V)
      f d 2 _ μ z l D E R (by omega) hK' hslots hm (entry_card V T) hcost
  refine ⟨X,Y,fx,fy,G,hx₀,hx₁.trans (Nat.pow_le_pow_right (by positivity) hkc),hdeg,hspan,?_⟩
  intro Γ hΓ hΓ' n F _ _ _ H
  have hprice := window_price hp' hg' hc hk hwidth hx₁ hΓ'
  have hbase : Fintype.card X ^ p ≤ Fintype.card n ^ k :=
    hform Γ (by exact_mod_cast hΓ) hprice n F H
  have hpos : 0 < Fintype.card n := by
    by_contra! hn
    have hn' : Fintype.card n = 0 := by omega
    have hk' : 0 < k := by unfold k Models.Parity.Sparse.scale; positivity
    have hx' : 0 < Fintype.card X := lt_of_lt_of_le (by positivity) hx₀
    rw [hn',zero_pow hk'.ne'] at hbase
    exact (pow_pos hx' p).not_ge hbase
  exact hbase.trans (Nat.pow_le_pow_right hpos hkc)

end DirectedSteiner.Lower
