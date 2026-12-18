import DirectedSteiner.Lower.Simultaneous

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

def Excludes {X T : Type} (G : Layered X T) (O : Finset (X × X))
    (K Γ : ℕ) (ρ size : ℝ) :=
  (∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
    (HasFormulation G Γ ρ r E ∨ HasLinearFormulation G Γ ρ r E) →
    size < Fintype.card r) ∧
  ∀ (W : Type) [Fintype W] (D : ArcCircuit X W),
    (DiscountGap G D K Γ ρ ∨ OptionalGap G O D K ρ) → size < Fintype.card W

def HardAt (L C : ℕ) (ratio size : ℕ → ℝ) :=
  ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T)
    (O : Finset (X × X)) (K t : ℕ),
    letI : Fintype X := fx
    letI : Fintype T := ft
    let n := Fintype.card X
    2^L ≤ n ∧ n ≤ (2^L)^C ∧ 2 ≤ 2^t ∧ 2^t ≤ n ∧
    (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
    O ⊆ G.arcs ∧ G.Spans (G.arcs \ O) ∧ 0 < K ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ ratio n → Excludes G O K (2^t) ρ (size n)

private theorem overhead_small {d : ℕ} (hd : 0 < d) :
    ∀ᶠ p : ℕ in atTop, (SAT.overhead p)^d ≤ p := by
  filter_upwards [SAT.subpolynomial (show (0:ℝ) < 1/(d:ℝ) by positivity)] with p h
  have h' := pow_le_pow_left₀ (by positivity) h d
  rw [← Real.rpow_mul_natCast (by positivity),one_div_mul_cancel (by positivity),
    Real.rpow_one] at h'
  exact_mod_cast h'

private theorem relaxed_discount {X T W : Type} {G : Layered X T} {D : ArcCircuit X W}
    {K : ℕ} {Γ ρ σ : ℝ} (hs : ρ ≤ σ)
    (h : DiscountGap G D K Γ ρ) : DiscountGap G D K Γ σ := by
  intro x
  refine ⟨(h x).1,fun hn => (h x).2 ?_⟩
  intro A hv hsp
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg K)).trans_lt (hn A hv hsp)

private theorem fit_threshold {C p g L W : ℕ} {γ B : ℝ}
    (hp : 0 < p) (hb : 0 < B) (hg : g ≤ W) (hw : SAT.overhead p ≤ W)
    (h : (B * ((C:ℝ)*L)^γ + 2) * (C*p*W^2:ℕ) ≤ (L:ℝ)) :
    (C:ℝ)*p*g*lg p ≤ L := by
  have hlog : lg p ≤ W := (Tradeoff.log_le hp).trans (Nat.cast_le.mpr hw)
  have h1 : (1:ℝ) ≤ B * ((C:ℝ)*L)^γ + 2 := by
    have : 0 ≤ B * ((C:ℝ)*L)^γ := by positivity
    linarith
  have h2 := (le_mul_of_one_le_left (Nat.cast_nonneg (C*p*W^2)) h1).trans h
  push_cast at h2
  apply le_trans _ h2
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hlog (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg)
      (by positivity)) (by positivity))

theorem stage_small (A : ℝ) (hA : 0 < A) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ p : ℕ in atTop, (stageLoss A p)^d ≤ p := by
  let B := A * d
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hb : 0 < B := by unfold B; positivity
  have hl : Tendsto (fun p : ℕ => lg p) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (2*(d:ℝ))),eventually_ge_atTop (2:ℕ),
    hl.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=1)).bound
      (by positivity : 0 < (1/(2*B))^2))] with p hx hp h
  have hx' : 2 ≤ lg p := by linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]
  have hy : 1 ≤ lg (lg p) := Encoding.log_one hx'
  change ‖lg (lg p) ^ 1‖ ≤ (1/(2*B))^2 * ‖lg p‖ at h
  rw [pow_one,Real.norm_of_nonneg (by positivity : 0 ≤ lg (lg p)),
    Real.norm_of_nonneg (by positivity : 0 ≤ lg p)] at h
  let r := Real.sqrt (lg p * lg (lg p))
  have hhi : B * r ≤ lg p / 2 := by
    apply (le_div_iff₀' hb).mp
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ lg p)).trans_eq
      (by field_simp)⟩
  have hbound : (stageLoss A p:ℝ) ≤ two (1+A*r) := by
    have h1 : 1 ≤ two (A*r) := by
      rw [← two_zero]
      apply two_mono.monotone
      unfold r
      positivity
    change (↑⌈two (A*r)⌉₊:ℝ) ≤ _
    rw [two_add,two_one]
    linarith only [h1,Nat.ceil_lt_add_one (two_nonneg (A*r))]
  have he : (1+A*r)*d ≤ lg p := by
    unfold B at hhi
    linarith only [hhi,hx]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) hbound d).trans
  rw [two_pow]
  exact (two_mono.monotone he).trans_eq (two_log (by positivity))

theorem circuit_frontier {η γ B : ℝ} (he : 0 ≤ η) (hg : 0 ≤ γ)
    (hs : η + γ < 1) (hb : 0 < B) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      HardAt L C (fun n => two (B * (lg n)^γ)) (fun n => two (B * (lg n)^(1+η))) := by
  obtain ⟨A,C,hA,hC,graphs⟩ := simultaneous_models (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  obtain ⟨d,hd,hbnd⟩ := balance_window he hg hs hb hC
  obtain ⟨M,hM⟩ := eventually_atTop.mp graphs
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((stage_small A hA (by omega : 1 ≤ 2*(2*d+2))).and
      (overhead_small (by omega : 0 < 2*(2*d+2))))
  refine ⟨C,hC,?_⟩
  filter_upwards [hbnd (M+R+1),eventually_gt_atTop (0:ℕ)] with L h hL
  obtain ⟨q,hq,hpow,hsize,hprice⟩ := h
  let p := 6*q
  let g := stageLoss A p
  let W := max g (SAT.overhead p)
  have hp : 0 < p := by unfold p; omega
  have hg' : 0 < g := Nat.ceil_pos.mpr (two_pos _)
  have hw : g ≤ W := le_max_left ..
  have hW : SAT.overhead p ≤ W := le_max_right ..
  have hpl : p ≤ L := (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.pow_le_pow_right hp (Nat.le_succ d)).trans hpow)
  obtain ⟨hgsmall,hosmall⟩ := hR p (by unfold p; omega)
  have hsmall : (W^2)^(2*d+2) ≤ L := by
    rw [← pow_mul]
    apply le_trans _ hpl
    rcases le_total g (SAT.overhead p) with h|h
    · rwa [show W = SAT.overhead p from max_eq_right h]
    · rwa [show W = g from max_eq_left h]
  have hcost := hprice (W^2) hsmall
  have hthreshold := fit_threshold hp hb hw hW hcost
  obtain ⟨X,T,fx,ft,G,K,O,hn,hu,hdeg,hsp,hK,ho,hopt,hdisc,havail⟩ :=
    (hM q (by omega) L hthreshold).1
  have hprice' : (B * ((C:ℝ)*L)^γ + 2) * (C*p*g:ℕ) ≤ (L:ℝ) := by
    apply le_trans _ hcost
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (hw.trans (Nat.le_self_pow (by decide) W))))
      (by positivity)
  obtain ⟨t,ht,htN,hgap⟩ := log_price hg hb hL hn hu hprice'
  have ht' : 2^t ≤ Fintype.card X :=
    (Nat.le_self_pow (show C*p*g ≠ 0 by positivity) _).trans htN
  refine ⟨X,T,fx,ft,G,O,K,t,hn,hu,ht,ht',hdeg,hsp,ho,hopt,hK,?_⟩
  intro ρ hr hs'
  have hr' : ρ ≤ (1-(1/4:ℝ))*↑(2^t:ℕ) := by
    push_cast
    linarith only [hs',hgap,show 0 ≤ (2:ℝ)^t by positivity]
  obtain ⟨form,circ⟩ := hdisc (2^t) ht htN
  constructor
  · intro r E _ _ _ H
    apply log_order he hb hL hC hn hu hsize
    exact form r E (Or.inl (relax_factor (by positivity) (by linarith only [hr]) hr'
      (H.elim id diagonal_lift)))
  · intro V _ D H
    apply log_order he hb hL hC hn hu hsize
    rcases H with h|h
    · exact circ V D (relaxed_discount hr' h)
    · have hρ : ρ ≤ (2:ℝ)^t := by
        linarith only [hs',hgap,show 0 ≤ (2:ℝ)^t by positivity]
      have hρ' : ρ^(C*p*g) ≤ Fintype.card X :=
        (pow_le_pow_left₀ (zero_le_one.trans hr) hρ _).trans (by exact_mod_cast htN)
      exact havail ρ hr hρ' V D h

end DirectedSteiner.Lower
