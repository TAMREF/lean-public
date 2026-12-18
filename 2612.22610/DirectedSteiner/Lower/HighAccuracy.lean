import DirectedSteiner.Lower.SavingClaims
import DirectedSteiner.Lower.PairLimits
import DirectedSteiner.Lower.CombinedGraph

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models Fixed Decoding.Fast

set_option maxHeartbeats 22000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem accuracy_gap {ζ Γ : ℝ} {p U : ℕ} (hz : 0 < ζ) (hz' : ζ ≤ 1/4)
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
theorem high_accuracy {I : Type} [Fintype I] {p d w n S Γ U D : ℕ} {ε : ℝ}
    (B : Blocks I p d) (hp : 2000 ≤ p) (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hi : Fintype.card I ≤ p) (hv : Fintype.card I ≤ 2^(p/1000))
    (hw : ∀ i, (B.vars i).card ≤ w) (hs : ∀ x, (1-ε/2)*(p:ℝ) ≤ B.count x)
    (he : 0 < ε) (he' : ε ≤ 1/4) (hm : 12 ≤ ε*p)
    (hΓ : 2 ≤ Γ) (ht : Γ*p^2 ≤ 2^U)
    (hrank : Fintype.card I * (max 65536 ⌈2*(p:ℝ)*((Γ:ℝ)-1)*2^Fintype.card I⌉₊)^8 ≤ 2^p)
    (hU : 0 < U) (A : Setup D (p*p*p) U)
    (hn : 2^((p*w + p*U*expense D (p*p*p))*201) ≤ n)
    (suff : FormAt n S Γ ((1-ε)*Γ) ∨ CircuitAt n S Γ ((1-ε)*Γ)) :
    (p:ℝ)*d / 2000 ≤ lg S := by
  have hJ : (0:ℝ) < 2^U := zero_lt_one.trans (one_lt_pow₀ (by norm_num) hU.ne')
  have hp' : 0 < p := by omega
  have hΓ' : (2:ℝ) ≤ Γ := by exact_mod_cast hΓ
  have hpR : (2000:ℝ) ≤ p := by exact_mod_cast hp
  have hthree (x) : 3 ≤ B.count x := by
    have hval : (3:ℝ) ≤ B.count x := by
      apply le_trans _ (hs x)
      linarith only [hpR,mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) p)]
    exact_mod_cast hval
  have hr : (0:ℝ) < (1-ε)*Γ := mul_pos (by linarith only [he']) (by linarith only [hΓ'])
  have hmass : (0:ℝ) < (1-ε/2)*p :=
    mul_pos (by linarith only [he']) (Nat.cast_pos.mpr hp')
  have gap := accuracy_gap (Γ:=(Γ:ℝ)) (p:=p) (U:=U) (half_pos he)
    (by linarith only [he']) (by linarith only [hm]) hp' (by positivity)
    (by exact_mod_cast ht)
  rw [show 1-2*(ε/2) = 1-ε by ring] at gap
  have hc : p * Fintype.card I * p ≤ p*p*p :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
  obtain ⟨Y,hY⟩ := B.consistency hp' hc
  let X := fun i (x : B.Tuple (2^p) i) => pad A.f A.slots (Y i x)
  let P := A.code.game X A.enc A.reader
  have H := A.code.laws X A.enc A.reader hp' A.hl A.hq
  have truth : Truthful P := by
    intro c v w e e' hb hb' i hi
    have answer (t : History (B.Tuple (2^p))) (z : Replies p A.K A.m) (hz : z ∈ P.clear t c) :
        z i = A.code.honest X t c i := not_not.mp (no_flag.mp (mem_filter.mp hz).2 i)
    apply congrArg (A.code.read A.enc A.reader c)
    rw [answer v e hb,answer w e' hb',Code.honest,Code.honest,hi]
  have witness (v : History (B.Tuple (2^p))) :
      P.witness v ↔ ∃ x, v = B.history x :=
    (pad_sum A.f A.slots (fun i => Y i (v i))).trans (hY v)
  have ready (x) := (witness _).mpr ⟨x,rfl⟩
  have few (y : Table I (2^p)) : Few P (B.negative y) (2^U) ((1-ε/2)*p) := by
    intro v h
    apply H.unflagged
    intro hwv
    obtain ⟨x,rfl⟩ := (witness v).mp hwv
    rw [B.selected_count] at h
    exact h.not_ge (hs _)
  have hchoices (i) : Fintype.card (B.Tuple (2^p) i) ≤ (2^p)^w := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by positivity) (hw i)
  obtain ⟨_,hsizes⟩ := A.code.sizes X A.enc A.reader (by omega) A.hl A.hq (by positivity)
    hchoices A.length A.alphabet
  have hsize : Fintype.card P.UnitNode ≤ n := by
    apply ((le_max_left _ _).trans hsizes).trans
    apply le_trans _ hn
    rw [← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ A.cost) _))
  have hk : (2:ℝ)^U ≤ Fintype.card (Terminal p (Bundle A.m A.l A.W) (Query A.K A.d U)) := by
    have ho : 2^U ≤ Fintype.card (Bundle A.m A.l A.W) :=
      (Nat.pow_le_pow_right (by decide) A.code.length).trans (Code.outputs A.reader A.hl)
    rw [Protocol.count_terminals]
    exact_mod_cast (ho.trans (Nat.le_self_pow hp'.ne' _)).trans (Nat.le_mul_of_pos_left _
      (Fintype.card_pos (α:=Query A.K A.d U)))
  let j := (p/1000)*d
  have hj : 2^j ≤ S := by
    rcases suff with F|C
    · obtain ⟨r,E,fr,ae,me,hb,Hf⟩ := F _ _ P.unitGraph hsize H.terminals
        (Ports.degree _) P.unit_feasible
      let _ := fr
      let _ := ae
      let _ := me
      have h := B.port_lower hd hu hthree hrank H ready truth
        (fun y => few (fun _ => y)) hJ hk hΓ' hmass.le hr gap
        (Hf.elim id diagonal_lift)
      by_contra! hlt
      have hle : Fintype.card r + 1 ≤ 2^j := Nat.succ_le_iff.mpr (hb.trans_lt hlt)
      have hbad := h.trans (Nat.pow_le_pow_left hle _)
      rw [← pow_mul,← pow_mul] at hbad
      apply (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) _).not_ge hbad
      unfold j
      rw [Nat.mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    · obtain ⟨W,fw,R,hb,hR⟩ := C _ _ P.unitGraph hsize H.terminals
        (Ports.degree _) P.unit_feasible (P.scale*(p+1))
      let _ := fw
      have strict := (mul_lt_mul_of_pos_left (by linarith : (p:ℝ)+1 < p+2) hr).trans_le gap
      obtain ⟨G,hP,hQ⟩ := B.discount_separates H ready truth few hJ hk
        (by linarith only [hΓ']) hmass.le strict R hR
      exact (B.lifted hp' (by omega) hu (by omega) hv G hP hQ).le.trans hb
  have hs' : (0:ℝ) < S := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hj)
  apply (two_le hs').mp
  have hfloor : (p:ℝ) ≤ 2000 * (↑(p/1000):ℝ) := by
    exact_mod_cast (show p ≤ 2000*(p/1000) by omega)
  have hbound : (p:ℝ)*d / 2000 ≤ j := by
    unfold j
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hfloor (Nat.cast_nonneg (α:=ℝ) d)]
  apply (two_mono.monotone hbound).trans
  rw [two_nat]
  exact_mod_cast hj

end DirectedSteiner.Lower
