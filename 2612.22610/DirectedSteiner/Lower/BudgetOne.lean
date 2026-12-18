import DirectedSteiner.Lower.Joint
import DirectedSteiner.Decoding.FastSupply

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Geometry Decoding.Fast

set_option maxHeartbeats 14000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

def DiscountsAt (n k S : ℕ) (ρ : ℝ) :=
  ∀ (X T : Type) [Fintype X] [Fintype T] (G : Layered X T),
    Fintype.card X ≤ n → Fintype.card T ≤ k → 0 < Fintype.card T →
    (∀ v, G.degree v ≤ 3) → G.Spans G.arcs →
    ∀ Γ : ℕ, 2 ≤ Γ → ∀ K : ℕ, ∃ (W : Type) (fw : Fintype W) (D : ArcCircuit X W),
      letI : Fintype W := fw
      Fintype.card W ≤ S ∧ DiscountGap G D K Γ ρ

def AvailabilityAt (n k S : ℕ) (ρ : ℝ) :=
  ∀ (X T : Type) [Fintype X] [Fintype T] (G : Layered X T),
    Fintype.card X ≤ n → Fintype.card T ≤ k → 0 < Fintype.card T →
    (∀ v, G.degree v ≤ 3) → G.Spans G.arcs →
    ∀ O ⊆ G.arcs, G.Spans (G.arcs \ O) → ∀ K : ℕ,
    ∃ (W : Type) (fw : Fintype W) (D : ArcCircuit X W),
      letI : Fintype W := fw
      Fintype.card W ≤ S ∧ OptionalGap G O D K ρ

private theorem one_envelope {D : ℕ} (hd : 1 ≤ D) {x : ℝ} (hx : 2 ≤ x) :
    let E := two ((10+9*(D:ℝ)) * (lg (lg (4*x)))^2)
    1 ≤ E ∧ (SAT.bits ⌈x⌉₊:ℝ) ≤ E ∧
    ∀ s : ℕ, 0 < s → s ≤ ⌈x⌉₊^3 → (↑(max 256 (expense D s)):ℝ) ≤ E := by
  intro E
  let b := lg (4*x)
  let y := lg b
  have hb : 2 ≤ b := by
    apply (two_le (show 0 < 4*x by linarith)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith
  have hy : 1 ≤ y := Encoding.log_one hb
  have hy' : y ≤ y^2 := le_self_pow₀ hy (by decide)
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hd₂ : 0 ≤ (D:ℝ)*y^2 := by positivity
  have he₀ : 256 ≤ E := by
    have he : two 8 ≤ E :=
      two_mono.monotone (show 8 ≤ (10+9*(D:ℝ))*y^2 by linarith)
    rw [show (8:ℝ) = ↑(8:ℕ) by norm_num,two_nat] at he
    norm_num at he
    exact he
  have hcx : (⌈x⌉₊:ℝ) ≤ 2*x := Tradeoff.round_up (by linarith)
  refine ⟨by linarith,?_,?_⟩
  · have hc : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
    have h₁ : lg ⌈x⌉₊ ≤ b :=
      log_mono (by positivity) (by linarith)
    apply (SAT.bits_log hc).trans
    apply (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)).trans
    have h₂ : 4*b = two (2+y) := by
      unfold y
      rw [two_add,two_log (by linarith : 0 < b),
        show (2:ℝ) = 1+1 by norm_num,two_add,two_one]; ring
    rw [h₂]
    exact two_mono.monotone (show 2+y ≤ (10+9*(D:ℝ))*y^2 by linarith)
  intro s hs hs'
  have hp : 2 ≤ lg (4*(s:ℝ)) := by
    apply (two_le (by positivity : 0 < 4*(s:ℝ))).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith only [show 1 ≤ (s:ℝ) by exact_mod_cast hs]
  have hl : lg (4*(s:ℝ)) ≤ 3*b := by
    have hu : 4*(s:ℝ) ≤ (4*x)^3 := by
      calc
        _ ≤ 4 * (⌈x⌉₊:ℝ)^3 := by gcongr; exact_mod_cast hs'
        _ ≤ 4 * (2*x)^3 := by gcongr
        _ ≤ (4*x)^3 := by linarith only [show 0 ≤ x^3 by positivity]
    apply (log_mono (by positivity) hu).trans_eq
    unfold b lg
    rw [Real.logb_pow]; norm_num
  have hll : lg (lg (4*(s:ℝ))) ≤ 3*y := by
    apply (le_two (by linarith : 0 < lg (4*(s:ℝ)))).mp
    apply le_trans _ (two_mono.monotone (show 2+y ≤ 3*y by linarith))
    unfold y
    rw [two_add,two_log (by linarith : 0 < b),
      show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith
  have hψ : Fixed.Binary.Design.psiOne s ≤ 9*y^2 :=
    (pow_le_pow_left₀ (zero_le_one.trans (Encoding.log_one hp)) hll 2).trans_eq (by ring)
  rw [Nat.cast_max]
  refine max_le (by exact_mod_cast he₀) ?_
  have hpos : 1 ≤ two (D*Fixed.Binary.Design.psiOne s) := by
    rw [← two_zero]
    exact two_mono.monotone (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  apply (Tradeoff.round_up hpos).trans
  rw [← two_one,← two_add]
  apply two_mono.monotone
  change 1+(D:ℝ)*Fixed.Binary.Design.psiOne s ≤ (10+9*(D:ℝ))*y^2
  linarith only [hy,hy',mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg (α:=ℝ) D)]

private theorem one_top {D : ℕ} (hd : 1 ≤ D) :
    Tendsto (fun x : ℝ => two ((10+9*(D:ℝ)) * (lg (lg (4*x)))^2)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (SAT.bits_top.comp (tendsto_nat_ceil_atTop (α:=ℝ)))
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  exact (one_envelope hd hx).2.1

private theorem block_budget {y t A : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (ha : 0 < A) :
    (blocksAt y t A:ℝ)*t*A ≤ y := by
  have hp : 0 < 6*t*A := by positivity
  have hf := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hy hp.le))
  unfold blocksAt
  push_cast
  linarith only [hf]

private theorem repetitions {b : ℕ} {E R : ℝ} (he : 1 ≤ E) (hb : b ≤ E) (hr : 1 ≤ R) :
    ∃ U : ℕ, 0 < U ∧ 16*b ≤ U ∧ R ≤ (↑(U/4:ℕ):ℝ) ∧ (U:ℝ) ≤ 24*E*R := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hceil := Nat.ceil_pos.mpr hR
  refine ⟨16*b+4*⌈R⌉₊,by omega,by omega,?_,?_⟩
  · exact (Nat.le_ceil R).trans (Nat.cast_le.mpr (by omega))
  · have hb' := hb.trans (le_mul_of_one_le_right (zero_le_one.trans he) hr)
    have hR' := le_mul_of_one_le_left hR.le he
    have hceil' := Nat.ceil_lt_add_one hR.le
    push_cast
    linarith only [hb',hR',hr,hceil']

private theorem one_limits {D C : ℕ} (hd : 1 ≤ D) (hC : 0 < C) {x y R : ℝ} (hx : 2*C ≤ x)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hr : 1 ≤ R) :
    let E := two ((10+9*(D:ℝ)) * (lg (lg (4*x)))^2)
    ∃ L U : ℕ, 0 < L ∧ 0 < U ∧
      (C:ℝ)*L ≤ x ∧ x ≤ 2*(C:ℝ)*L ∧ R ≤ (↑(U/4:ℕ):ℝ) ∧
      (U:ℝ) ≤ 24 * E * R ∧
      let p := blocksAt y U (2*C*E)
      0 < p → 16*SAT.bits p ≤ U ∧ p*U*(max 256 (expense D (p*p*L))) ≤ L ∧
        (↑(p*U*(max 256 (expense D (p*p*L))):ℕ):ℝ) ≤ y := by
  intro E
  have hc : 1 ≤ (C:ℝ) := by exact_mod_cast hC
  have hc' : 0 < (C:ℝ) := Nat.cast_pos.mpr hC
  obtain ⟨he,hbits,hover⟩ := one_envelope hd (by linarith only [hc,hx] : 2 ≤ x)
  obtain ⟨U,hU,hbitsU,hR,hupper⟩ := repetitions he hbits hr
  let L := ⌊x/(C:ℝ)⌋₊
  have hdiv : 1 ≤ x/(C:ℝ) := (le_div_iff₀ hc').mpr (by linarith only [hc,hx])
  have hL : 0 < L := Nat.floor_pos.mpr hdiv
  have hlo : (C:ℝ)*L ≤ x := by
    rw [mul_comm]
    exact (le_div_iff₀ hc').mp (Nat.floor_le (zero_le_one.trans hdiv))
  have hhi : x ≤ 2*(C:ℝ)*L := by
    have h : x/(C:ℝ) ≤ 2*L := Tradeoff.round_down hdiv
    exact ((div_le_iff₀ hc').mp h).trans_eq (by ring)
  refine ⟨L,U,hL,hU,hlo,hhi,hR,hupper,?_⟩
  intro p hp
  have hc₂ : 1 ≤ 2*(C:ℝ) := by linarith only [hc]
  have ha : 1 ≤ 2*(C:ℝ)*E := one_le_mul_of_one_le_of_one_le hc₂ he
  have hbudget : (p:ℝ)*U*(2*(C:ℝ)*E) ≤ y :=
    block_budget hy (Nat.cast_pos.mpr hU) (zero_lt_one.trans_le ha)
  have hp' : p ≤ ⌈x⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (p:ℝ) ≤ p*(U:ℝ) := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hU)
      _ ≤ p*(U:ℝ)*(2*(C:ℝ)*E) := le_mul_of_one_le_right (by positivity) ha
      _ ≤ _ := hbudget.trans (hyx.trans (Nat.le_ceil x))
  have hL' : L ≤ ⌈x⌉₊ := (Nat.cast_le (α:=ℝ)).mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) hc).trans (hlo.trans (Nat.le_ceil x)))
  have hsize : p*p*L ≤ ⌈x⌉₊^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hp' hp') hL').trans_eq (by ring)
  have he' := hover (p*p*L) (by positivity) hsize
  push_cast at he'
  have hcost : (↑(p*U*(max 256 (expense D (p*p*L))):ℕ):ℝ) * (2*C) ≤ y := by
    push_cast
    calc
      _ ≤ (p:ℝ)*U*E*(2*C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity)
      _ = (p:ℝ)*U*(2*C*E) := by ring
      _ ≤ _ := hbudget
  refine ⟨(Nat.mul_le_mul_left 16 (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 4 hp'))).trans
    hbitsU,?_,(le_mul_of_one_le_right (by positivity) hc₂).trans hcost⟩
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hc₂)
  rw [mul_comm (L:ℝ)]
  exact hcost.trans (hyx.trans hhi)

private theorem fit_power {m n : ℕ} (hn : 0 < n) (h : (m:ℝ) ≤ lg n) :
    2^m ≤ n := by
  have h' := (two_le (show (0:ℝ) < n by positivity)).mpr h
  rw [two_nat] at h'
  exact_mod_cast h'

private theorem joint_bound {n k S p L U C H : ℕ} {ρ : ℝ} (hr : 1 ≤ ρ)
    (hj : Joint (1/2) p L U C H)
    (hn : (2^L)^C ≤ n) (hk : 2^H ≤ k) (hu : 2*ρ ≤ (fuel U:ℝ))
    (suf : SufficesAt n k S ρ ∨ DiscountsAt n k S ρ ∨ AvailabilityAt n k S ρ) :
    (2^L)^p ≤ S^C := by
  obtain ⟨X,T,fx,ft,G,K,O,hx₁,hx₂,ht₁,ht₂,hdeg,hsp,_,ho,hopt,hprice,havail⟩ := hj
  let : Fintype X := fx
  let : Fintype T := ft
  have hΓ : 2 ≤ fuel U := by exact_mod_cast (show 2 ≤ (fuel U:ℝ) by linarith)
  have hρ : ρ ≤ (1-(1/2:ℝ))*fuel U := by linarith
  obtain ⟨lift,circuit⟩ := hprice _ hΓ le_rfl
  apply (Nat.pow_le_pow_left hx₁ p).trans
  rcases suf with h|h|h
  · obtain ⟨r,E,fr,a,m,hord,Hf⟩ :=
      h X T G (hx₂.trans hn) (ht₂.trans hk) ht₁ hdeg hsp (fuel U) hΓ
    let : Fintype r := fr
    let : AddCommGroup E := a
    let : Module ℝ E := m
    have h' := relax_factor (by positivity) (by linarith : 0 < ρ) hρ (Hf.elim id diagonal_lift)
    exact (lift r E (.inl h')).trans (Nat.pow_le_pow_left hord _)
  · obtain ⟨W,fw,D,hord,hD⟩ :=
      h X T G (hx₂.trans hn) (ht₂.trans hk) ht₁ hdeg hsp (fuel U) hΓ K
    let : Fintype W := fw
    refine (circuit W D ?_).trans (Nat.pow_le_pow_left hord _)
    intro x
    refine ⟨(hD x).1,fun hgap => (hD x).2 ?_⟩
    intro A ha hs
    exact (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg K)).trans_lt (hgap A ha hs)
  · obtain ⟨W,fw,D,hord,hD⟩ :=
      h X T G (hx₂.trans hn) (ht₂.trans hk) ht₁ hdeg hsp O ho hopt K
    let : Fintype W := fw
    exact (havail ρ hr (by linarith) W D hD).trans (Nat.pow_le_pow_left hord _)

theorem budget_transfer {D C : ℕ} (hd : 1 ≤ D) (hc : 1 ≤ C)
    (graphs : ∀ᶠ q : ℕ in atTop, ∀ L U : ℕ, let p := 6*q
      16*SAT.bits p ≤ U → p*U*256 ≤ L → p*U*expense D (p*p*L) ≤ L →
      Joint (1/2) p L U C (p*U*expense D (p*p*L))) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ k S : ℕ, 2 ≤ k → k ≤ n →
      ∀ ρ : ℝ, 1 ≤ ρ → (SufficesAt n k S ρ ∨ DiscountsAt n k S ρ ∨ AvailabilityAt n k S ρ) →
        lg n * lg k / two (A * (lg (lg (4 * lg n)))^2) ≤ lg (max n S) * lg (2*ρ) := by
  let α := 10+9*(D:ℝ)
  refine ⟨3*α,by unfold α; positivity,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp graphs
  let P := 6*(M+1)
  let c := 1/(24*(C:ℝ)^2)
  have hc' : 0 < c := by unfold c; positivity
  have hlog : Tendsto (fun n : ℕ => lg n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hlog.eventually (eventually_ge_atTop (2*(C:ℝ))),
    ((one_top hd).comp hlog).eventually (eventually_ge_atTop
      (2*(C:ℝ)*24*((P:ℝ)+6+1/c)))] with n hn hx hlarge k S hk hkn ρ hr H
  let x := lg n
  let y := lg k
  let R := lg (2*ρ)
  let E := two (α * (lg (lg (4*x)))^2)
  let A := 2*(C:ℝ)*E
  let B := 24*E
  have he : 0 < E := two_pos _
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hy : 0 ≤ y := zero_le_one.trans (Encoding.log_one (by exact_mod_cast hk))
  have hyx : y ≤ x := log_mono (by positivity) (by exact_mod_cast hkn)
  have hR : 1 ≤ R := Encoding.log_one (by linarith)
  obtain ⟨L,U,hl,hu,hnl,hnr,hrU,hU,hfit⟩ := one_limits hd hc hx hy hyx hR
  have hU' : 0 < (U:ℝ) := by positivity
  have main : P ≤ blocksAt y U A →
      c * (blocksAt y U A:ℝ) * x ≤ lg (max n S) := by
    intro h
    let q := ⌊y / (6*U*A)⌋₊
    have heq : blocksAt y U A = 6*q := rfl
    have hq : M ≤ q := by change 6*(M+1) ≤ 6*q at h; omega
    have hp : 0 < blocksAt y U A := lt_of_lt_of_le (by unfold P; positivity) h
    obtain ⟨htest,hbudget,hterm⟩ := hfit hp
    let p := 6*q
    have hbefore : p*U*256 ≤ L :=
      (Nat.mul_le_mul_left _ (le_max_left _ _)).trans hbudget
    have hsub : p*U*expense D (p*p*L) ≤ p*U*max 256 (expense D (p*p*L)) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have hj := hM q hq L U htest hbefore (hsub.trans hbudget)
    have hn' : (2^L)^C ≤ n := by
      rw [← pow_mul,mul_comm L]
      exact fit_power (by omega) (by rw [Nat.cast_mul]; exact hnl)
    have hk' : 2^(p*U*expense D (p*p*L)) ≤ k :=
      fit_power (by omega) ((Nat.cast_le.mpr hsub).trans hterm)
    have hρ : 2*ρ ≤ (fuel U:ℝ) := by
      have hh := two_mono.monotone hrU
      rw [two_nat,two_log (by linarith : 0 < 2*ρ)] at hh
      unfold fuel; push_cast; exact hh
    have hlo := joint_bound hr hj hn' hk' hρ H
    rw [heq]
    apply budget_rank hn hc hnr
    exact (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^L)
      (by omega : q ≤ 6*q)).trans (hlo.trans (Nat.pow_le_pow_left (by omega) _))
  have hprod := size_product hy hyx hU' ha hR hc' (show (U:ℝ) ≤ B*R from hU) main
  have hmax : x ≤ lg (max n S) := log_mono (by positivity) (le_max_left _ _)
  rw [max_eq_right hmax] at hprod
  apply le_trans _ hprod
  apply div_le_div_of_nonneg_left (mul_nonneg (hy.trans hyx) hy) (by positivity)
  change 2*(C:ℝ)*24*((P:ℝ)+6+1/c) ≤ E at hlarge
  calc
    _ = (2*(C:ℝ)*24*((P:ℝ)+6+1/c))*E^2 := by unfold A B; ring
    _ ≤ E*E^2 := mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)
    _ = E^3 := by ring
    _ = _ := by unfold E x; rw [two_pow]; congr 1; push_cast; ring

end DirectedSteiner.Lower
