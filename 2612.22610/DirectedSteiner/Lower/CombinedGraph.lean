import DirectedSteiner.Lower.JointCircuit
import DirectedSteiner.Lower.Joint
import DirectedSteiner.Lower.Heights
import DirectedSteiner.Lower.ParityStrategy

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Models Models.Parity.Sparse Geometry Fixed

set_option maxHeartbeats 18000000
set_option maxRecDepth 6000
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

private theorem coded_rank {M d q L a r : ℕ} (ha : 4 ≤ a)
    (hl : 20 < d) (hlin : q ≤ 4 * scale a * d) (hL : 0 < L)
    (hsize : M ≤ (2^L)^((3*a+1)*201)) (h : (2^L)^d ≤ (r+1)^20) :
    M^(6*q) ≤ r^(100000000*a*scale a) := by
  have htwo : 2 ≤ r := by
    by_contra! hr
    have hbad : (2:ℕ)^d ≤ 2^20 :=
      (Nat.pow_le_pow_left (Nat.le_self_pow hL.ne' 2) d).trans
        (h.trans (Nat.pow_le_pow_left (by omega) _))
    exact (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) hl).not_ge hbad
  have hr : r+1 ≤ r^2 := by nlinarith
  apply (Nat.pow_le_pow_left hsize (6*q)).trans
  rw [← pow_mul]
  have t : (3*a+1)*201*(6*q) ≤ d*(2500000*a*scale a) := by
    calc
      _ ≤ (3*a+1)*201*(6*(4*scale a*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlin)
      _ = ((3*a+1)*201*6*4)*(scale a*d) := by ring
      _ ≤ (2500000*a)*(scale a*d) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  apply (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^L) t).trans
  rw [pow_mul]
  apply (Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left hr _)) _).trans_eq
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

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

private theorem original_size {I : Type} [Fintype I] {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C]
    {P : Protocol (S.Tuple N) Z F C B} {α β : ℝ} (H : P.Laws α β) (hc : ∀ x, 0 < S.count x) :
    N ≤ Fintype.card (Protocol.Node (S.Tuple N) Z F C) := by
  rcases Nat.eq_zero_or_pos N with hN|hN
  · exact hN.trans_le (Nat.zero_le _)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hc 0)
  have hv : (S.vars i).Nonempty := by
    by_contra hn
    have hbad (x) : S.bad i x :=
      S.localBad i 0 x (fun j hj => (hn ⟨j,hj⟩).elim) (Finset.mem_filter.mp hi).2
    have hm := S.zero i
    simp only [mass,ind,hbad,ite_true,mul_one,S.density.norm] at hm
    exact (Nat.cast_pos.mpr (Fintype.card_pos (α:=Bits I)) : (0:ℝ) < _).ne' hm
  obtain ⟨j,hj⟩ := hv
  have hp : 0 < (P.codes i (fun _ => ⟨0,hN⟩)).card := by
    rw [H.size]
    exact H.pos
  obtain ⟨z,_⟩ := Finset.card_pos.mp hp
  let f : Fin N → (Protocol.Node (S.Tuple N) Z F C) := fun a =>
    Protocol.decideAt ⟨i,(fun _ => z),fun _ => a⟩
  apply (Fintype.card_fin N).ge.trans
  apply Fintype.card_le_of_injective f
  intro a b he
  have hd := Sum.inl.inj (Sum.inr.inj he)
  have ht := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hd).2)).2
  exact congrFun ht ⟨j,hj⟩

set_option linter.unusedVariables false in
theorem combined_graph {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/2) {a : ℕ}
    (ha : 4 ≤ a) (ha' : (2:ℝ) ≤ (ξ/2)*a) :
    ∀ᶠ q : ℕ in atTop, ∀ L U : ℕ, let p := 6*q
      16 * SAT.bits p ≤ U → p*U*256 ≤ L →
      ∀ (K Z W : Type) [Field K] [Fintype K] [Fintype Z] [Fintype W] [DecidableEq W]
        (f : ZMod 2 →+* K) (d b m μ z l : ℕ) (A : Code K (d*b) U m)
        (E : K ↪ Vec Fixed.Bit l) (R : Reader (Index K d l) Z W),
        0 < l → 2*(d*b) ≤ Fintype.card K → p*p*L ≤ b^d*U → m ≤ μ*U →
        Fintype.card Z ≤ 2^z → p*U*loss d l μ z ≤ L →
        let k := 100000000*a*Models.Parity.Sparse.scale a
        Joint ξ p L U k (p*U*loss d l μ z) ∧ Plain p L U k := by
  let ζ := ξ/2
  have hz : 0 < ζ := half_pos hx
  have hz' : ζ ≤ 1/4 := by unfold ζ; linarith
  have ht : Tendsto (fun q : ℕ => ((6*q:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q (by decide : 0 < 6))
        tendsto_id)
  filter_upwards [eventually_ge_atTop (scale a * (16*a)), eventually_ge_atTop (3:ℕ),
    ht.eventually (eventually_ge_atTop (6/ζ))] with q hq hq3 hbig
  intro L U p hU hL K Z W _ _ _ _ _ f d b m μ z l A E R hl hK hslots hm hzsize hcost
  have hp : 16 ≤ p := by unfold p; omega
  have hp' : 0 < p := by omega
  have hu' : 0 < U := by have := SAT.bits_lower hp'; omega
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hcard : Fintype.card (Var q) = 3*q := by simp [Var]
  have hsmall : Fintype.card (Var q) ≤ p := by rw [hcard]; unfold p; omega
  obtain ⟨hΓ,hfuel⟩ := budget_fuel hp' hU
  have hΓ' : 2 ≤ (fuel U:ℝ) := by exact_mod_cast hΓ
  have hposΓ : 0 ≤ (fuel U:ℝ)-1 := by linarith only [hΓ']
  have hrank : Fintype.card (Var q) *
      (max 65536 ⌈2*(p:ℝ)*((fuel U:ℝ)-1)*2^Fintype.card (Var q)⌉₊)^8 ≤ 2^L := by
    apply le_trans _ (budget_threshold hp hu' hL)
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
  obtain ⟨hterm,hsizes⟩ := A.sizes X E R (by omega) hl hK (by positivity) hv hm hzsize
  have hsize := (le_max_left _ _).trans hsizes
  have ⟨hlim,hn⟩ := coded_size ha hsize hcost
  have hk : (2:ℝ)^U ≤ Fintype.card (Terminal p (Bundle m l W) (Query K d U)) := by
    have ho : 2^U ≤ Fintype.card (Bundle m l W) :=
      (Nat.pow_le_pow_right (by decide) A.length).trans (Code.outputs R hl)
    rw [Protocol.count_terminals]
    exact_mod_cast (ho.trans (Nat.le_self_pow hp'.ne' _)).trans (Nat.le_mul_of_pos_left _
      (Fintype.card_pos (α:=Query K d U)))
  have gap := budget_gap (Γ:=(fuel U:ℝ)) (p:=p) (U:=U) hz hz'
    ((div_le_iff₀' hz).mp hbig) hp' (by positivity) (by exact_mod_cast hfuel)
  rw [show 1-2*ζ = 1-ξ by unfold ζ; ring] at gap
  intro k
  have hr20 : 20 < r := by clear * - hr ha; omega
  have hmass : 0 < (1-ζ)*(p:ℝ) := mul_pos (by linarith only [hz']) (by positivity)
  have hdim := hr'.trans_eq hcard.symm
  have ready (x) := (hw _).mpr ⟨x,rfl⟩
  have shared (y : Bits (Fin (2^L))) := few (fun _ => y)
  constructor
  · apply S.joint_circuit ha hu hp hU hL (by omega) hdim hlin hsmall hthree H
      ready truth few hk hterm hlim hmass hΓ hfuel gap
    intro γ hγ hγ' n F _ _ _ Hn
    apply coded_rank ha hr20 hlin hLp hlim
    exact S.price_range (by omega) hdim hthree hrank H ready truth shared (by positivity) hk hΓ'
      hmass.le (by linarith only [hu]) gap (by exact_mod_cast hγ) (by exact_mod_cast hγ')
      (Hn.elim id diagonal_lift)
  · let V := Protocol.Node (S.Tuple (2^L)) (Bundle m l Z) (Bundle m l W) (Query K d U)
    let T := Terminal p (Bundle m l W) (Query K d U)
    let M := fuel U * Protocol.normalizer p (Bundle m l W)
    have hcardV : Fintype.card V ≤ Fintype.card P.UnitNode := by
      apply Fintype.card_le_of_injective (fun x : V => Ports.stop P.graph x 0)
      exact fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1
    have hcV : 2^L ≤ Fintype.card V :=
      original_size S H (fun x => (by decide : 0 < 3).trans_le (hthree x))
    have hm' : 1 ≤ M := Nat.mul_pos (by omega : 0 < fuel U) H.positive
    have hnorm : Protocol.normalizer p (Bundle m l W) ≤ Fintype.card T := by
      unfold T Protocol.normalizer
      rw [Protocol.count_terminals]
      exact (Nat.pow_le_pow_right H.pos (Nat.sub_le p 1)).trans
        (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Query K d U)))
    have hk' : 2 ≤ k :=
      (show 2 ≤ 100000000*a by omega).trans
        (Nat.le_mul_of_pos_right _ (by unfold scale; positivity))
    have hM : M ≤ (2^L)^k := by
      have hf : fuel U ≤ Fintype.card T := by
        apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self U 4))
        exact_mod_cast hk
      have hT : Fintype.card T ≤ 2^L := hterm.trans (Nat.pow_le_pow_right (by decide) hcost)
      exact (Nat.mul_le_mul (hf.trans hT) (hnorm.trans hT)).trans
        (by rw [← sq]; exact Nat.pow_le_pow_right (by positivity) hk')
    refine ⟨V,T,inferInstance,inferInstance,P.graph,M,hcV,hcardV.trans hn,hm',hM,
      rfl,P.feasible,?_⟩
    intro ρ hρ hρ' n F _ _ _ Hn
    apply coded_rank ha hr20 hlin hLp
      (Nat.le_self_pow (by positivity : (3*a+1)*201 ≠ 0) (2^L))
    have hh : ρ ≤ (1-ξ)*fuel U := by
      linarith only [hρ',mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (fuel U))]
    exact S.integral_lower (by omega) hdim hthree hrank H ready truth shared (by positivity)
      hk hΓ hmass.le (by linarith only [hρ])
      ((mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ ↑p+2)).trans gap) Hn

end DirectedSteiner.Lower
