import DirectedSteiner.Lower.SelectionFit
import DirectedSteiner.Lower.RapidBoth

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Models Models.Parity.Sparse Geometry Fixed

set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 32768

private theorem budget_fuel {p U : ℕ} (hp : 0 < p) (hu : 16 * SAT.bits p ≤ U) :
    2 ≤ fuel U ∧ fuel U * p^2 ≤ 2^U := by
  have hb := SAT.bits_lower hp
  have h : p ≤ 2^SAT.bits p := (by omega : p ≤ 4*p).trans (SAT.order_lower p)
  constructor
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ U/4)
  · apply (Nat.mul_le_mul_left (fuel U) (Nat.pow_le_pow_left h 2)).trans
    rw [fuel, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem budget_threshold {p L U : ℕ} (hp : 16 ≤ p) (hu : 0 < U)
    (hL : p*U*256 ≤ L) :
    p * (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^p⌉₊)^8 ≤ 2^L := by
  have hp' : 0 < p := by omega
  have ht : 2*p*fuel U*2^p ≤ 2^(3*p+U) := by
    calc
      _ ≤ 2^p * 2^p * 2^U * 2^p := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p))
          Nat.lt_two_pow_self.le)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : U/4 ≤ U)))
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hm : max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^p⌉₊ ≤ 2^(3*p+U) := by
    refine max_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ 3*p+U)) ?_
    apply Nat.ceil_le.mpr
    calc
      _ ≤ 2*(p:ℝ)*(fuel U:ℝ)*2^p := by gcongr; linarith
      _ ≤ _ := by exact_mod_cast ht
  apply (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hm 8)).trans
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hpu := Nat.le_mul_of_pos_right p hu
  have hup := Nat.le_mul_of_pos_left U hp'
  omega

private theorem budget_gap {ζ Γ : ℝ} {p U : ℕ} (hz : 0 < ζ) (hz' : ζ ≤ 1/4)
    (hbig : 6 ≤ ζ * p) (hp : 0 < p) (hg : 0 ≤ Γ) (ht : Γ*(p:ℝ)^2 ≤ 2^U) :
    ((1-2*ζ)*Γ)*((p:ℝ)+2) ≤ Γ*((1-ζ)*p) / (1+3*Γ*((1-ζ)*p)/2^U) := by
  let m := (1-ζ)*p
  have hm : 0 ≤ m := mul_nonneg (by linarith) (by positivity)
  have hm' : m ≤ p := mul_le_of_le_one_left (by positivity) (by linarith)
  have hterm : 3*Γ*m/2^U ≤ ζ/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < p)
    calc
      _ ≤ p * (3*Γ*(p:ℝ)) := by gcongr
      _ = 3 * (Γ*(p:ℝ)^2) := by ring
      _ ≤ 3 * 2^U := by gcongr
      _ ≤ p * (ζ/2*2^U) := by
        linarith only [mul_le_mul_of_nonneg_right hbig (by positivity : (0:ℝ) ≤ 2^U)]
  have hpos : 0 ≤ 1-2*ζ := by linarith
  change ((1-2*ζ)*Γ)*((p:ℝ)+2) ≤ Γ*m / (1+3*Γ*m/2^U)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((1-2*ζ)*Γ)*((p:ℝ)+2)*(1+ζ/2) := by gcongr
    _ = Γ * ((1-2*ζ)*(1+ζ/2)*((p:ℝ)+2)) := by ring
    _ ≤ Γ * ((1-3*ζ/2)*((p:ℝ)+2)) := by
      apply mul_le_mul_of_nonneg_left _ hg
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [sq_nonneg ζ]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hg
      unfold m
      linarith only [hz,hbig]

private theorem missed_bound {ζ : ℝ} {b q : ℕ}
    (hb : 4 ≤ b) (hb' : (2:ℝ) ≤ ζ*b) :
    ((9*q/b:ℕ):ℝ) ≤ ζ*((6*q:ℕ):ℝ) := by
  have hm : ((9*q/b:ℕ):ℝ)*b ≤ 9*(q:ℝ) := by exact_mod_cast Nat.div_mul_le_self (9*q) b
  have hp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  apply le_of_mul_le_mul_right _ hp
  push_cast
  linarith only [hm,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg q),Nat.cast_nonneg (α:=ℝ) q]

private theorem coded_size {M a L p U D : ℕ} (ha : 4 ≤ a)
    (h : M ≤ ((2^L)^(3*a)*2^(p*U*D))^201) (hL : p*U*D ≤ L) :
    M ≤ (2^L)^((3*a+1)*201) ∧ M ≤ (2^L)^(100000000*a*scale a) := by
  have hm : M ≤ (2^L)^((3*a+1)*201) := by
    rw [pow_mul,pow_succ]
    exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) hL)) _)
  exact ⟨hm,hm.trans (Nat.pow_le_pow_right (by positivity)
    ((by omega : (3*a+1)*201 ≤ 100000000*a).trans
      (Nat.le_mul_of_pos_right _ (by unfold scale; positivity))))⟩

private theorem shared_instance {ξ u c : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/2)
    {a q L U g : ℕ} (ha : 4 ≤ a) (ha' : (2:ℝ) ≤ (ξ/2)*a)
    (hq : scale a * (16*a) ≤ q) (hq3 : 3 ≤ q) (hbig : 6/(ξ/2) ≤ (↑(6*q:ℕ):ℝ))
    (hU : 16 * SAT.bits (6*q) ≤ U) (hL : (6*q)*U*256 ≤ L)
    (samples : ∀ (I : Type) [Fintype I] (p d U M : ℕ) (S : Blocks I p d)
      (Z F C B : Type) [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
      (P : Protocol (S.Tuple (2^L)) Z F C B) (ε m ξ z : ℝ) (allowed : ℝ → Prop),
      16 ≤ p → 2 ≤ d → d ≤ Fintype.card I → Fintype.card I ≤ L → (∀ x, 3 ≤ S.count x) →
      Fintype.card I * (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^Fintype.card I⌉₊)^8 ≤ M →
      (M:ℝ) ≤ two (u*L/2) → 2*z ≤ two (u*L*d/8000) →
      P.Laws ε (1/2^U) → (∀ x, P.witness (S.history x)) →
      Truthful P → (∀ y, Few P (S.negative y) (2^U) m) →
      (2:ℝ)^U ≤ Fintype.card (Terminal p F C) → 0 < m → ξ ≤ 1/2 →
      2 ≤ fuel U → fuel U*p^2 ≤ 2^U →
      (1-ξ)*fuel U*((p:ℝ)+2) ≤ fuel U*m / (1+3*(fuel U:ℝ)*m/2^U) →
      (∀ r, 1 ≤ r → allowed r → r ≤ (fuel U:ℝ)/2) →
      S.selectedArcs P ⊆ P.unitGraph.arcs ∧
      P.unitGraph.Spans (P.unitGraph.arcs \ S.selectedArcs P) ∧
      S.Samples P.unitGraph (P.scale*(p+1)) (S.selectedArcs P)
        (S.discountBits P) (S.optionalBits P) ξ z (two (u*L)) allowed)
    (K Z W : Type) [Field K] [Fintype K] [Fintype Z] [Fintype W] [DecidableEq W]
    (f : ZMod 2 →+* K) (d b m μ z l : ℕ) (A : Code K (d*b) U m)
    (E : K ↪ Vec Fixed.Bit l) (R : Reader (Index K d l) Z W)
    (hl : 0 < l) (hK : 2*(d*b) ≤ Fintype.card K) (hslots : (6*q)*(6*q)*L ≤ b^d*U)
    (hm : m ≤ μ*U) (hzsize : Fintype.card Z ≤ 2^z) (hcost : (6*q)*U*loss d l μ z ≤ L)
    (scaleFit : ∀ d n : ℕ,
                           let p := 6*q
                           let k := 100000000*a*scale a
                           let C := 64 + 2048*k*k
                           d ≥ 1 → q ≤ 4*scale a*d → 2^L ≤ n → n ≤ (2^L)^k →
                           (↑(2^(p*U*256):ℕ):ℝ) ≤ two (u*L/2) ∧
                           2*two (c*u*p*lg n) ≤ two (u*L*d/8000) ∧
                           ∀ r : ℝ, 1 ≤ r → r^(C*p*g) ≤ n → r ≤ (fuel U:ℝ)/2) :
    let k := 100000000*a*scale a
    SharedInputs ξ u c (6*q) L (64+2048*k*k) g := by
  intro k
  let p := 6*q
  let ζ := ξ/2
  have hz : 0 < ζ := half_pos hx
  have hz' : ζ ≤ 1/4 := by unfold ζ; linarith
  have hp : 16 ≤ p := by unfold p; omega
  have hp' : 0 < p := by omega
  have hu' : 0 < U := by have := SAT.bits_lower (by omega : 0 < 6*q); omega
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hcard : Fintype.card (Var q) = 3*q := by simp [Var]
  have hsmall : Fintype.card (Var q) ≤ p := by rw [hcard]; unfold p; omega
  obtain ⟨hΓ,hfuel⟩ := budget_fuel hp' hU
  have hΓ' : 2 ≤ (fuel U:ℝ) := by exact_mod_cast hΓ
  have hposΓ : 0 ≤ (fuel U:ℝ)-1 := by linarith only [hΓ']
  have hrank : Fintype.card (Var q) *
      (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^Fintype.card (Var q)⌉₊)^8 ≤ 2^(p*U*256) := by
    apply le_trans _ (budget_threshold hp hu' le_rfl)
    apply Nat.mul_le_mul hsmall
    apply Nat.pow_le_pow_left
    apply max_le_max le_rfl
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hsmall) (by positivity)
  obtain ⟨r,S,hr,hr',hlin,hvars,hcount,_⟩ := hard_family ha hq
  have hc : p * Fintype.card (Var q) * L ≤ p*p*L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsmall)
  have hall (x) : (1-ζ)*(p:ℝ) ≤ S.count x := by
    have hu : (p:ℝ) ≤ (S.count x:ℝ) + ((9*q/a:ℕ):ℝ) := by exact_mod_cast hcount x
    have hf : ((9*q/a:ℕ):ℝ) ≤ ζ*(p:ℝ) := missed_bound ha ha'
    linarith only [hu,hf]
  have hthree (x) : 3 ≤ S.count x := by
    have := hcount x
    have hdv : 9*q/a ≤ 9*q/4 := Nat.div_le_div_left ha (by decide)
    clear * - this hdv hq3
    omega
  -- Match the variable equality used by the abstract block formulation.
  let _ : DecidableEq (Var q) := fun x y => Classical.propDecidable (x = y)
  obtain ⟨Y,hY⟩ := S.consistency hp' hc
  let X := fun i (x : S.Tuple (2^L) i) => pad f hslots (Y i x)
  let P := A.game X E R
  have H := A.laws X E R hp' hl hK
  have truth : Truthful P := by
    intro c v w e e' hb hb' i hi
    have answer (t : History (S.Tuple (2^L))) (z : Replies p K m) (hz : z ∈ P.clear t c) :
        z i = A.honest X t c i := not_not.mp (no_flag.mp (Finset.mem_filter.mp hz).2 i)
    apply congrArg (A.read E R c)
    rw [answer v e hb,answer w e' hb',Code.honest,Code.honest,hi]
  have hw (v : History (S.Tuple (2^L))) :
      P.witness v ↔ ∃ x, v = S.history x :=
    (pad_sum f hslots (fun i => Y i (v i))).trans (hY v)
  have few (y : Table (Var q) (2^L)) : Few P (S.negative y) (2^U) ((1-ζ)*p) := by
    intro v hv
    apply H.unflagged
    intro hwv
    obtain ⟨x,rfl⟩ := (hw v).mp hwv
    rw [S.selected_count] at hv
    exact hv.not_ge (hall _)
  have hv (i) : Fintype.card (S.Tuple (2^L) i) ≤ (2^L)^(3*a) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by positivity) (hvars i)
  obtain ⟨_,hsizes⟩ := A.sizes X E R (by omega) hl hK (by positivity) hv hm hzsize
  have hsize := (le_max_left _ _).trans hsizes
  have ⟨_,hn⟩ := coded_size ha hsize hcost
  have hk : (2:ℝ)^U ≤ Fintype.card (Terminal p (Bundle m l W) (Query K d U)) := by
    have ho : 2^U ≤ Fintype.card (Bundle m l W) :=
      (Nat.pow_le_pow_right (by decide) A.length).trans (Code.outputs R hl)
    rw [Protocol.count_terminals]
    exact_mod_cast (ho.trans (Nat.le_self_pow hp'.ne' _)).trans (Nat.le_mul_of_pos_left _
      (Fintype.card_pos (α:=Query K d U)))
  have gap := budget_gap (Γ:=(fuel U:ℝ)) (p:=p) (U:=U) hz hz'
    ((div_le_iff₀' hz).mp hbig) hp' (by positivity) (by exact_mod_cast hfuel)
  rw [show 1-2*ζ = 1-ξ by unfold ζ; ring] at gap
  have hr20 : 20 < r := by clear * - hr ha; omega
  have hmass : 0 < (1-ζ)*(p:ℝ) := mul_pos (by linarith only [hz']) (by positivity)
  have hdim := hr'.trans_eq hcard.symm
  have ready (x) := (hw _).mpr ⟨x,rfl⟩
  have hlo := S.alphabet_lower H (fun x => (by decide : 0 < 3).trans_le (hthree x))
  have hpL : p ≤ L := (Nat.le_mul_of_pos_right _ hu').trans
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 256)).trans hL)
  have hk' : 0 < k := by unfold k scale; positivity
  obtain ⟨hrate,hpay,hprice⟩ := scaleFit r _ (by omega) hlin hlo hn
  obtain ⟨hO,hspan,win⟩ := samples _ _ _ _ _ S _ _ _ _ P _ _ ξ _
    (fun x => x^((64+2048*k*k)*p*g) ≤ (Fintype.card P.UnitNode:ℝ))
    hp (by omega) hdim (hsmall.trans hpL) hthree hrank hrate hpay H ready truth
    few hk hmass hu hΓ hfuel gap hprice
  have hkc : k ≤ 64 + 2048*k*k := by
    have := Nat.le_mul_of_pos_right (2048*k) hk'
    omega
  refine ⟨Var q,P.UnitNode,Terminal p (Bundle m l W) (Query K d U),inferInstance,
    inferInstance,inferInstance,r,S,P.unitGraph,P.scale*(p+1),_,_,_,hlo,
    hn.trans (Nat.pow_le_pow_right (by positivity) hkc),Ports.degree P.graph,P.unit_feasible,
    Nat.mul_pos (Protocol.scale_pos H) (Nat.succ_pos _),hO,?_,win⟩
  intro t
  apply (hspan t).mono
  intro e he
  convert he using 1
  congr 3
  apply Subsingleton.elim

theorem shared_graph {ξ : ℝ} (hx : 0 < ξ) (hu : ξ < 1/2) :
    ∃ (A c : ℝ) (C : ℕ), 0 < A ∧ 0 < c ∧ 0 < C ∧
      ∀ u : ℝ, 0 < u → u < 1 → ∀ᶠ q : ℕ in atTop,
        ∀ (L g : ℕ),
                     let p := 6*q
                     rapidLoss A p ≤ g → (C:ℝ)*p*g*lg p ≤ L →
                     SharedInputs ξ u c p L C g := by
  obtain ⟨D,A,hA,_,up,fit⟩ := rapid_supply
  obtain ⟨a,ha⟩ := exists_nat_gt (2/(ξ/2))
  have ha' : 2 ≤ (ξ/2) * a := ((div_lt_iff₀' (half_pos hx)).mp ha).le
  have ha4 : 4 ≤ a := by
    have : 4 ≤ (a:ℝ) := by linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg a)]
    exact_mod_cast this
  let k := 100000000*a*Models.Parity.Sparse.scale a
  let C := 64 + 2048*k*k
  have hc : 0 < C := by unfold C; omega
  have ht : Tendsto (fun q : ℕ => 6*q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q (by decide : 0 < 6)) tendsto_id
  obtain ⟨c,hc',calcFit⟩ := selection_fit ha4
  refine ⟨A,c,C,hA,hc',hc,?_⟩
  intro u hu₀ hu₁
  obtain ⟨L₀,tests⟩ := eventually_atTop.1 (sample_bound hu₀ hu₁)
  have top : Tendsto (fun q : ℕ => ((6*q:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have lossTop := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (up.comp ht)
  filter_upwards [ht.eventually fit, eventually_ge_atTop (3:ℕ),
    eventually_ge_atTop (scale a * (16*a)),ht.eventually (eventually_ge_atTop L₀),
    top.eventually (eventually_ge_atTop (6/(ξ/2))),calcFit u hu₀ hu₁,
    lossTop.eventually (eventually_ge_atTop (512/u))]
    with q small hq3 hq hL₀ hbig sc h512 L g p hg hl
  have hp : 2 ≤ p := by unfold p; omega
  have hp' : 0 < p := by omega
  let r := rapidLoss A p
  obtain ⟨hr,hr',_,get⟩ := small
  have hlow : (C:ℝ)*p*r*lg p ≤ L := by
    have hp1 := Encoding.log_one (by exact_mod_cast hp : (2:ℝ) ≤ p)
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hg) (by positivity)) (by linarith)
  let U := L / (p*r)
  obtain ⟨hU,hub,hslots,hwidth⟩ :=
    large_window (C:=C) (p:=p) (g:=r) (by unfold C; omega) hp hr hr' hlow
  have hu' : 0 < U := lt_of_lt_of_le (Nat.mul_pos (by decide)
    ((by decide : 0 < 2).trans_le (SAT.bits_lower hp'))) hU
  obtain ⟨P,hcode,hloss⟩ := get U hu'
  have hfit : p*p*L ≤ 2^P.d * U := hslots.trans (Nat.mul_le_mul_right _ hcode)
  have hcost : p*U*Fixed.loss P.d P.l P.μ P.z ≤ L :=
    (Nat.mul_le_mul_left _ hloss).trans hub
  have hbound : p*U*256 ≤ L := (Nat.mul_le_mul_left _ hr).trans hub
  have hlarge : 32 ≤ U := by have := SAT.bits_lower hp'; omega
  have hL : L₀ ≤ L := hL₀.trans ((Nat.le_mul_of_pos_right p hu').trans
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 256)).trans hbound))
  refine shared_instance hx hu.le ha4 ha' hq hq3 hbig hU hbound (tests L hL)
    P.K P.Z P.W P.f P.d 2 P.m P.μ P.z P.l P.code P.enc P.reader P.hl P.hq hfit
    P.length P.alphabet hcost ?_
  intro d n _ _ _ hd hd' hn hn'
  obtain ⟨ht₁,ht₂,ht₃⟩ := sc L U r d n hr ((div_le_iff₀' hu₀).mp h512)
    hlarge hub hwidth hd hd' hn hn'
  refine ⟨ht₁,ht₂,fun x hx' h => ht₃ x hx' ?_⟩
  exact (pow_le_pow_right₀ hx' (Nat.mul_le_mul_left _ hg)).trans h

theorem shattered_graph {ξ : ℝ} (hx : 0 < ξ) (hu : ξ < 1/2) :
    ∃ (A c : ℝ) (C : ℕ), 0 < A ∧ 0 < c ∧ 0 < C ∧
      ∀ u : ℝ, 0 < u → u < 1 → ∀ᶠ q : ℕ in atTop,
        ∀ L : ℕ, let p := 6*q
                 let g := stageLoss A p
                 (C:ℝ)*p*g*lg p ≤ L → SharedInputs ξ u c p L C g := by
  obtain ⟨A,c,C,hA,hc,hC,H⟩ := shared_graph hx hu
  have ht : Tendsto (fun q : ℕ => ((6*q:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun q => Nat.le_mul_of_pos_left q (by decide : 0 < 6)) tendsto_id)
  have logt := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp ht
  refine ⟨A,c,C,hA,hc,hC,?_⟩
  intro u hl hu'
  filter_upwards [H u hl hu',logt.eventually (eventually_ge_atTop (2:ℝ)),
    logt.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=3)).bound
        (by norm_num : (0:ℝ) < 1/16)),eventually_ge_atTop (1:ℕ)]
    with q ready hlog hsmall hq L p g hL
  apply ready L g _ hL
  have hp : 0 < p := by unfold p; omega
  have hx' : 2 ≤ lg p := hlog
  have hy : 1 ≤ lg (lg p) := Encoding.log_one hx'
  have hlg : lg (4*(p:ℝ)) = 2+lg p := by
    apply two_mono.injective
    rw [two_log (by positivity),two_add,two_log (by positivity),
      show (2:ℝ) = ↑(2:ℕ) by norm_num,two_nat]
    norm_num
  have hc : lg (lg (4*(p:ℝ))) ≤ 2*lg (lg p) := by
    apply (le_two (by rw [hlg]; linarith)).mp
    rw [hlg,two_mul,two_add,two_log (by linarith)]
    nlinarith
  change ‖(lg (lg p))^3‖ ≤ 1/16 * ‖lg p‖ at hsmall
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (lg (lg p))^3),
    Real.norm_of_nonneg (by linarith : 0 ≤ lg p)] at hsmall
  apply Nat.ceil_mono
  apply two_mono.monotone
  apply mul_le_mul_of_nonneg_left _ hA.le
  have hn : 0 ≤ lg (lg (4*(p:ℝ))) := by
    rw [hlg]
    exact zero_le_one.trans (Encoding.log_one (by linarith))
  apply (pow_le_pow_left₀ hn hc 2).trans
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ lg (lg p) by linarith)]

end DirectedSteiner.Lower
