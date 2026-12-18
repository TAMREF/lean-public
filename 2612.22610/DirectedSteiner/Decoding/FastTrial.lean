import DirectedSteiner.Decoding.FastSetup

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Decoding.Fast
open Tradeoff Fixed.Syndrome

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

variable {D s u r h : ℕ} {B : Bounds}

private theorem lg_pow {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2^k) : lg n ≤ k := by
  apply (le_two (Nat.cast_pos.mpr hn)).mp
  rw [two_nat]
  exact_mod_cast hk

private theorem run_cost {n w z b l : ℕ} (hz : 0 < z) (hb : b ≤ z) (hl : l ≤ z)
    (h : max n w ≤ 2^(201*(3*b+l))) :
    w + n^6 + 2^z ≤ 2^(7250*z) := by
  have hmax : max n w ≤ 2^(804*z) :=
    h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hn,hw⟩ := max_le_iff.mp hmax
  have hsum : w+n^6 ≤ 2^(4824*z+1) := by
    apply Clique.sum_power (by decide)
    · exact hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (Nat.pow_le_pow_left hn 6).trans_eq
        (by rw [← pow_mul]; congr 1; omega)
  exact (Clique.sum_power (by decide) hsum
    (Nat.pow_le_pow_right (by decide) (by omega : z ≤ 4824*z+1))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem parameters (hf : fits D s h u) :
    0 < cap D s ∧ SAT.blocks s h ≤ cap D s ∧ h*u*expense D s ≤ cap D s := by
  obtain ⟨hp,hs,_,_,hh,he,_⟩ := hf
  refine ⟨?_,?_,he⟩
  · by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero,mul_zero] at hh
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < h)).mpr
    rw [Nat.succ_mul,mul_comm (cap D s)]
    omega

private theorem combine_often {J : Type} [Fintype J] [DecidableEq J]
    {D : J → Decision} (j : J) (hj : Often (D j).accept) :
    Often (Decision.combine D).accept := by
  let T (i : J) := univ.filter fun t => i = j → (D i).accept t
  have sub : Fintype.piFinset T ⊆ univ.filter (fun t => (Decision.combine D).accept t) := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,j,(mem_filter.mp (Fintype.mem_piFinset.mp ht j)).2 rfl⟩
  have rest : ∏ i ∈ univ.erase j, (T i).card =
      ∏ i ∈ univ.erase j, Fintype.card (D i).Tape := by
    refine prod_congr rfl fun i hi => ?_
    simp [T,(mem_erase.mp hi).1]
  unfold Often
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card sub))
  change 2 * Fintype.card (∀ i, (D i).Tape) ≤ 3 * (Fintype.piFinset T).card
  rw [Fintype.card_piFinset,Fintype.card_pi,
    ← mul_prod_erase _ (fun i => (T i).card) (mem_univ j),rest,
    ← mul_prod_erase _ (fun i => Fintype.card (D i).Tape) (mem_univ j),
    ← mul_assoc,← mul_assoc,show T j = univ.filter (D j).accept by simp [T]]
  exact Nat.mul_le_mul_right _ hj

private theorem padded (hr : r ≤ s) (x : Fin h → Fin r → ZMod 2) :
    (∑ i, embed hr (x i)) = 0 ↔ (∑ i, x i) = 0 := by
  constructor
  · intro he
    funext j
    have hj := congrFun he (Fin.castLE hr j)
    simpa only [Finset.sum_apply,embed,Fin.val_castLE,dite_eq_left j.isLt,Pi.zero_apply] using hj
  · intro he
    funext j
    by_cases hj : j.val < r
    · simpa only [Finset.sum_apply,embed,dite_eq_left hj,Pi.zero_apply] using congrFun he ⟨j.val,hj⟩
    · simp [Finset.sum_apply,embed,hj]

theorem trial (P : Setup D s u) (A : Algorithm B) (hf : fits D s h u)
    {V : Fin h → Type} [∀ i, Fintype (V i)] (X : ∀ i, V i → Fin s → ZMod 2)
    (hv : ∀ i, Fintype.card (V i) ≤ 2^(3*SAT.blocks s h)) :
    let R := attempt P A h hf.1 X
    (∀ w, R.accept w → ∃ v : History V, (∑ i, X i (v i)) = 0) ∧
    (A.Deterministic → R.Deterministic) ∧
    (∀ w, R.steps w ≤ 2^(7250*cap D s)) ∧
    (covers D s h u B → (∃ v : History V, (∑ i, X i (v i)) = 0) → Often R.accept) := by
  let X' := fun i v => Fixed.pad P.f P.slots (X i v)
  let G := P.code.game X' P.enc P.reader
  let n := Fintype.card G.UnitNode
  let k := Fintype.card (Terminal h (Fixed.Bundle P.m P.l P.W) (Fixed.Query P.K P.d u))
  let N := 2^(3*SAT.blocks s h)
  let l := h*u*expense D s
  have hp : 0 < h := lt_of_lt_of_le (by decide : 0 < 2) hf.1
  have hu : UnitInstance G.unitGraph :=
    ⟨Ports.degree _,Ports.unit_cost _,G.unit_feasible,(P.code.laws X' P.enc P.reader hp P.hl P.hq).terminals⟩
  let run := A.operate G.unitGraph hu
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨G.unitGraph.root⟩
  have hk : 0 < k := hu.terminal
  have hn' : 0 < N := by unfold N; positivity
  obtain ⟨ht,hcost⟩ := P.code.sizes X' P.enc P.reader hf.1 P.hl P.hq hn' hv P.length P.alphabet
  have hpow : 2^(h*u*Fixed.loss P.d P.l P.μ P.z) ≤ 2^l :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ P.cost)
  have hb : max n (P.code.work X' P.enc P.reader N) ≤ 2^(201*(3*SAT.blocks s h+l)) := by
    apply hcost.trans
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left N hpow) 201).trans_eq
    unfold N
    rw [← pow_add,← pow_mul,mul_comm _ 201]
  refine ⟨?_,fun ha => ha G.unitGraph hu,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv⟩ := hw.2.2.2
    exact ⟨v,(Fixed.pad_sum P.f P.slots (fun i => X i (v i))).mp
      (Protocol.verified (P:=G) (A:=G.denormalize (run.output w)) (v:=v) hv).1⟩
  · intro w
    obtain ⟨hz,hs,hl⟩ := parameters hf
    exact (Run.limited run (test:=fun U => (G.inspect (G.denormalize U)).Nonempty)
      (work:=P.code.work X' P.enc P.reader N) (t:=2^cap D s) w).trans
        (run_cost hz hs hl hb)
  · rintro hc ⟨v,hv⟩
    have hlog : lg n ≤ 201 * (3*(SAT.blocks s h:ℝ) + (l:ℝ)) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
        lg_pow hn ((max_le_iff.mp hb).1)
    obtain ⟨htime,hgap⟩ := hc n k hn hk hlog (lg_pow hk (ht.trans hpow))
    have hcut : two (B.tau n k) ≤ (↑(2^cap D s:ℕ):ℝ) := by
      have he := two_mono.monotone htime
      rw [two_nat] at he
      exact_mod_cast he
    apply run.good.mono
    intro w hw
    refine ⟨min_eq_right (Nat.cast_le.mp ((run.worst w).trans hcut)),hw.1,hw.2.1,?_⟩
    exact (P.code.gap X' P.enc P.reader hp P.hl P.hq (B.ratio_pos n k).le (B.ratio_gap hgap) hw).mpr
      ⟨v,(Fixed.pad_sum P.f P.slots (fun i => X i (v i))).mpr hv⟩

theorem batch_bound (get : ∀ u, 0 < u → Setup D s u) (A : Algorithm B) (hr : r ≤ s)
    (v : ℕ) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2)
    (hz : SAT.bits s ≤ cap D s) (ht : ∃ h u, fits D s h u ∧ covers D s h u B) :
    let R := batch get A hr v Y b
    Fixed.Transfer.solves (∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = b) R ∧
    (A.Deterministic → R.Deterministic) ∧ ∀ w, R.steps w ≤ 2^(10000*cap D s) := by
  obtain ⟨h₀,u₀,hf₀,hc₀⟩ := ht
  have hs : 0 < s := (by decide : 0 < 2).trans_le (hf₀.1.trans hf₀.2.1)
  have hbits : s+1 ≤ 2^SAT.bits s := (show s+1 ≤ 4*s by omega).trans (SAT.order_lower s)
  have hcount : (candidates D s).card ≤ 2^(2*cap D s) := by
    have h : s+1 ≤ 2^cap D s := hbits.trans (Nat.pow_le_pow_right (by decide) hz)
    unfold candidates
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,two_mul,pow_add]
    exact Nat.mul_le_mul h h
  let R (i : candidates D s) :=
    let hf := (mem_filter.mp i.property).2
    let hp : 0 < i.val.1 := lt_of_lt_of_le (by decide : 0 < 2) hf.1
    let g := (balanced hp s).choose
    Decision.combine fun w : ↥(weights g v) =>
      attempt (get i.val.2 hf.2.2.1) A i.val.1 hf.1
        (V:=fun j => ↥(choices g w.val j))
        (fun j x => embed hr (entry Y b hp j x.val))
  let yes := ∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = b
  have H (i : candidates D s) :
      (∀ w, (R i).accept w → yes) ∧ (A.Deterministic → (R i).Deterministic) ∧
      (∀ w, (R i).steps w ≤ 2^(7251*cap D s)) ∧
      (covers D s i.val.1 i.val.2 B → yes → Often (R i).accept) := by
    have hf : fits D s i.val.1 i.val.2 := (mem_filter.mp i.property).2
    have hp : 0 < i.val.1 := lt_of_lt_of_le (by decide : 0 < 2) hf.1
    let g := (balanced hp s).choose
    let J := ↥(weights g v)
    let V (w : J) (j : Fin i.val.1) := ↥(choices g w.val j)
    let X (w : J) (j : Fin i.val.1) (x : V w j) := embed hr (entry Y b hp j x.val)
    let tests (w : J) := attempt (get i.val.2 hf.2.2.1) A i.val.1 hf.1 (X w)
    have heq : yes ↔ ∃ w : J, ∃ x : History (V w), (∑ j, X w j (x j)) = 0 := by
      unfold yes
      rw [decoding g hp v Y b]
      constructor
      · rintro ⟨w,hw,U,hU,he⟩
        exact ⟨⟨w,hw⟩,fun j => ⟨U j,hU j⟩,
          (padded hr (fun j => entry Y b hp j (U j))).mpr he⟩
      · rintro ⟨w,x,he⟩
        exact ⟨w.val,w.property,fun j => (x j).val,fun j => (x j).property,
          (padded hr (fun j => entry Y b hp j (x j).val)).mp he⟩
    have hc : Fintype.card J ≤ 2^cap D s := by
      have full (j : Fin i.val.1) : (part g j).card ≤ s := by
        simpa only [Fintype.card_fin] using card_le_univ (part g j)
      rw [Fintype.card_coe]
      apply (enumeration g v s full).1.trans
      apply (Nat.pow_le_pow_left hbits i.val.1).trans
      rw [← pow_mul,mul_comm (SAT.bits s)]
      exact Nat.pow_le_pow_right (by decide) hf.2.2.2.2.2.2
    have hv (w : J) (j : Fin i.val.1) :
        Fintype.card (V w j) ≤ 2^(3*SAT.blocks s i.val.1) := by
      have small : ∀ j, (part g j).card ≤ SAT.blocks s i.val.1 := (balanced hp s).choose_spec
      rw [Fintype.card_coe]
      exact ((enumeration g v _ small).2 w.val j).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have spec (w : J) := trial (get i.val.2 hf.2.2.1) A hf (X w) (hv w)
    refine ⟨?_,fun ha => Decision.deterministic (R:=tests) (fun w => (spec w).2.1 ha),?_,?_⟩
    · rintro t ⟨w,hw⟩
      exact heq.mpr ⟨w,(spec w).1 (t w) hw⟩
    · intro t
      apply (Decision.combine_cost (R:=tests) (fun w => (spec w).2.2.1) t).trans
      exact (Nat.mul_le_mul_right _ hc).trans_eq (by rw [← pow_add]; congr 1; omega)
    · intro cover hy
      obtain ⟨w,hw⟩ := heq.mp hy
      exact combine_often (D:=tests) w ((spec w).2.2.2 cover hw)
  refine ⟨⟨?_,?_⟩,fun ha => Decision.deterministic (R:=R) (fun i => (H i).2.1 ha),?_⟩
  · rintro w ⟨i,hi⟩
    exact (H i).1 (w i) hi
  · intro hy
    let i : candidates D s := ⟨(h₀,u₀),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hf₀.2.1),mem_range.mpr (Nat.lt_succ_of_le hf₀.2.2.2.1)⟩,
      hf₀⟩⟩
    exact combine_often (D:=R) i ((H i).2.2.2 hc₀ hy)
  · intro w
    apply (Decision.combine_cost (R:=R) (fun i => (H i).2.2.1) w).trans
    rw [Fintype.card_coe]
    apply (Nat.mul_le_mul_right _ hcount).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end DirectedSteiner.Decoding.Fast
