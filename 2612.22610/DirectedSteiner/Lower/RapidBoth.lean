import DirectedSteiner.Lower.RapidSupply

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 20000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

private theorem rapid_parameters {ξ : ℝ} {p L U k H g C : ℕ}
    (hp : 0 < p) (hg : 0 < g) (hk : 0 < k) (hc : 2048*k*k ≤ C)
    (hU : 32 ≤ U) (hcost : p*U*g ≤ L) (hwidth : L ≤ 16*(U/4)*p*g)
    (joint : Joint ξ p L U k H) (plain : Plain p L U k) :
    BothInputs ξ p g L C ∧ Heights p g L C := by
  have hc' : 2048*k ≤ C := (Nat.le_mul_of_pos_right _ hk).trans hc
  have hkc : k ≤ C := by omega
  have hC : 0 < C := by omega
  have hU' : 0 < U := by omega
  have hpL : p ≤ L :=
    (Nat.le_mul_of_pos_right p hU').trans ((Nat.le_mul_of_pos_right _ hg).trans hcost)
  have hL : 0 < L := hp.trans_le hpL
  let b := (Geometry.fuel U:ℝ)/2
  have hb : b = (2:ℝ)^(U/4-1) := by
    unfold b Geometry.fuel
    push_cast
    rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),← pow_succ,Nat.sub_add_cancel (by omega)]
  have hb' : 1 ≤ b := hb.symm ▸ one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hprice : ((2:ℝ)^L)^(48*k) ≤ b^(C*p*g) := by
    rw [hb,← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    calc
      _ ≤ 16*(U/4)*p*g*(48*k) := Nat.mul_le_mul_right _ hwidth
      _ ≤ 16*(2*(U/4-1))*p*g*(48*k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (by omega))))
      _ = (U/4-1)*(1536*k*p*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  constructor
  · obtain ⟨X,T,fx,ft,G,K,O,hlo,hhi,_,_,hdeg,hspan,hK,ho,hopt,hdisc,havail⟩ := joint
    have hpos : 0 < Fintype.card X := lt_of_lt_of_le (by positivity) hlo
    have price (ρ : ℝ) (h : ρ^(C*p*g) ≤ Fintype.card X) : ρ ≤ b := by
      by_contra! hlt
      have hu : (Fintype.card X:ℝ) ≤ ((2:ℝ)^L)^k := by exact_mod_cast hhi
      have hu' : (Fintype.card X:ℝ) ≤ ((2:ℝ)^L)^(48*k) :=
        hu.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
      exact (pow_lt_pow_left₀ hlt (zero_le_one.trans hb') (by positivity : C*p*g ≠ 0)).not_ge
        (h.trans (hu'.trans hprice))
    have raise (r : ℕ) (hr : (Fintype.card X)^p ≤ r^k) : (Fintype.card X)^p ≤ r^C := by
      have hr' : 0 < r := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_pow hk.ne'] at hr
        exact (pow_pos hpos p).not_ge hr
      exact hr.trans (Nat.pow_le_pow_right hr' hkc)
    refine ⟨X,T,fx,ft,G,K,O,hlo,hhi.trans (Nat.pow_le_pow_right (by positivity) hkc),
      hdeg,hspan,hK,ho,hopt,?_,?_⟩
    · intro Γ hΓ hΓ'
      have hl : (Γ:ℝ) ≤ b := price Γ (by exact_mod_cast hΓ')
      have hγ : Γ ≤ Geometry.fuel U :=
        Nat.cast_le.mp (hl.trans (half_le_self (Nat.cast_nonneg _)))
      obtain ⟨form,circ⟩ := hdisc Γ hΓ hγ
      exact ⟨fun r E _ _ _ h => raise _ (form r E h),fun W _ D h => raise _ (circ W D h)⟩
    · intro ρ hρ hρ' W _ D h
      exact raise _ (havail ρ hρ (price ρ hρ') W D h)
  · obtain ⟨X,T,fx,ft,G,M,hlo,hhi,hm,hM,hheight,hspan,bound⟩ := plain
    have hsmall : 64*k*k ≤ C := (Nat.mul_le_mul_right _ (by omega : 64*k ≤ 2048*k)).trans hc
    exact both_heights G hp hg hL hk hsmall hlo hhi hm hM hheight
      (hpL.trans Nat.lt_two_pow_self.le) hspan hb' hprice bound

theorem large_window {C p g L : ℕ} (hC : 64 ≤ C) (hp : 2 ≤ p)
    (hg : 256 ≤ g) (hg' : 2*g ≤ p) (hl : (C:ℝ)*p*g*lg p ≤ L) :
    let U := L / (p*g)
    16*SAT.bits p ≤ U ∧ p*U*g ≤ L ∧ p*p*L ≤ p^4*U ∧ L ≤ 16*(U/4)*p*g := by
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
    exact le_of_eq (by ring)
  · rw [mul_assoc _ p g]
    exact hL.trans (Nat.mul_le_mul_right _ (by omega))

theorem rapid_models {ξ : ℝ} (hx : 0 < ξ) (hu : ξ < 1/2) :
    ∃ (A : ℝ) (C : ℕ), 0 < A ∧ 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ L : ℕ, let p := 6*q
               let g := rapidLoss A p
               (C:ℝ)*p*g*lg p ≤ L →
               BothInputs ξ p g L C ∧ Heights p g L C := by
  obtain ⟨D,A,hA,_,_,fit⟩ := rapid_supply
  obtain ⟨a,ha⟩ := exists_nat_gt (2/(ξ/2))
  have ha' : 2 ≤ (ξ/2) * a := ((div_lt_iff₀' (half_pos hx)).mp ha).le
  have ha4 : 4 ≤ a := by
    have : 4 ≤ (a:ℝ) := by linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg a)]
    exact_mod_cast this
  let k := 100000000*a*Models.Parity.Sparse.scale a
  let C := 64 + 2048*k*k
  have hc : 0 < C := by unfold C; omega
  have hk : 0 < k := by unfold k Models.Parity.Sparse.scale; positivity
  have hC : 2048*k*k ≤ C := by unfold C; omega
  have ht : Tendsto (fun q : ℕ => 6*q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q (by decide : 0 < 6)) tendsto_id
  refine ⟨A,C,hA,hc,?_⟩
  filter_upwards [combined_graph hx hu.le ha4 ha',ht.eventually fit,eventually_ge_atTop (1:ℕ)]
    with q graph small hq L p g hl
  have hp : 2 ≤ p := by unfold p; omega
  have hp' : 0 < p := by omega
  obtain ⟨hg,hgp,_,get⟩ := small
  have hg' : 0 < g := by apply lt_of_lt_of_le (by decide : 0 < 256) hg
  let U := L / (p*g)
  obtain ⟨hU,hub,hslots,hwidth⟩ :=
    large_window (C:=C) (p:=p) (g:=g) (by unfold C; omega) hp hg hgp hl
  have hu' : 0 < U := lt_of_lt_of_le (Nat.mul_pos (by decide)
    ((by decide : 0 < 2).trans_le (SAT.bits_lower hp'))) hU
  obtain ⟨P,hcode,hloss⟩ := get U hu'
  have hfit : p*p*L ≤ 2^P.d * U := hslots.trans (Nat.mul_le_mul_right _ hcode)
  have hcost : p*U*Fixed.loss P.d P.l P.μ P.z ≤ L :=
    (Nat.mul_le_mul_left _ hloss).trans hub
  have hbound : p*U*256 ≤ L := (Nat.mul_le_mul_left _ hg).trans hub
  obtain ⟨joint,plain⟩ :=
    graph L U hU hbound P.K P.Z P.W P.f P.d 2 P.m P.μ P.z P.l P.code P.enc
      P.reader P.hl P.hq hfit P.length P.alphabet hcost
  have hlarge : 32 ≤ U := by
    have := SAT.bits_lower hp'
    omega
  exact rapid_parameters hp' hg' hk hC hlarge hub hwidth joint plain

end DirectedSteiner.Lower
