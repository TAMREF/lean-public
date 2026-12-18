import DirectedSteiner.Lower.XorReduction

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed
open Filter Lower Decoding.Fast
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {p s w D : ℕ}

def narrow (lam : ℝ) (p L : ℕ) (g : ℝ) := ⌊lam * L / (2*p*g)⌋₊

private theorem loss_le_index {A : ℝ} (hA : 0 < A) :
    ∀ᶠ p : ℕ in atTop, two (A*(lg (lg (4*(p:ℝ))))^2) ≤ p := by
  have ht : Tendsto (fun p : ℕ => lg (4*(p:ℝ))) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop (4:ℕ),ht.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=2)).bound
      (by positivity : 0 < 1/(2*A)))] with p hp hx h
  let x := lg (4*(p:ℝ))
  change 1 ≤ x at hx
  change ‖(lg x)^2‖ ≤ 1/(2*A) * ‖x‖ at h
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by linarith : 0 ≤ x)] at h
  have h₂ : x ≤ 2*lg p := by
    have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
    have hb : 4*(p:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [hp']
    apply (log_mono (by positivity) hb).trans_eq
    unfold lg
    rw [Real.logb_pow]
    norm_num
  apply (two_le (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left h hA.le).trans (by
    rw [← mul_assoc,show A * (1/(2*A)) = 1/2 by field_simp]
    linarith only [h₂])

private theorem split_size {L n : ℕ} (hp : 0 < p) (hpL : p ≤ L)
    (hL : 2*lg (2*(p:ℝ)) ≤ L) (hn : 2^L/p ≤ n) :
    (L:ℝ) / 2 ≤ lg n := by
  have hn' : 1 ≤ n := le_trans ((Nat.le_div_iff_mul_le hp).mpr (by
    rw [one_mul]
    exact hpL.trans Nat.lt_two_pow_self.le)) hn
  have hb : 2^L ≤ n * (2*p) := by
    have h : 2^L < (n+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le hn)
    exact h.le.trans ((Nat.mul_le_mul_right _ (by omega : n+1 ≤ n*2)).trans_eq
      (mul_assoc n 2 p))
  have ht : (L:ℝ) ≤ lg n + lg (2*(p:ℝ)) := by
    apply two_mono.le_iff_le.mp
    rw [two_nat,two_add,two_log (by positivity),two_log (by positivity)]
    exact_mod_cast hb
  linarith only [hL,ht]

private theorem fit_narrow {lam g : ℝ} {L : ℕ} (hlam : 0 < lam)
    (hp : 0 < p) (hd : 4 ≤ lam*p) (hg : 0 < g) (hgp : g ≤ p)
    (hL : 2*(p:ℝ)*g ≤ lam * L) :
    let w := narrow lam p L g
    1 ≤ w ∧ p*L ≤ p^4*w ∧ p*(w:ℝ)*g ≤ lam*((L:ℝ)/2) := by
  intro w
  have hw : 1 ≤ w := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < 2*(p:ℝ)*g)).mpr
    (by simpa only [Nat.cast_one,one_mul] using hL))
  have hx : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hu : (w:ℝ) ≤ lam*L/(2*p*g) := Nat.floor_le (by positivity)
  have hl : lam*L/(2*p*g) < (w:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨hw,?_,by linarith only [(le_div_iff₀ (by positivity : 0 < 2*(p:ℝ)*g)).mp hu]⟩
  have hfit : lam*L ≤ lam*(p:ℝ)^3*w := by
    calc
      _ ≤ (2*(w:ℝ)) * (2*p*g) :=
        (div_le_iff₀ (by positivity)).mp (by linarith only [hl,hx])
      _ ≤ (2*(w:ℝ)) * (2*p*p) := by gcongr
      _ = 4*(p:ℝ)^2*w := by ring
      _ ≤ (lam*p)*(p:ℝ)^2*w := by gcongr
      _ = _ := by ring
  have hdim : (L:ℝ) ≤ (p:ℝ)^3*w := by
    apply le_of_mul_le_mul_left _ hlam
    rwa [← mul_assoc]
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  exact (mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg p)).trans_eq (by ring)

theorem decision_lower (P : Setup D (p^4) w) (fit : p^4 ≤ 2^P.d) (hs : s ≤ p^4*w)
    {V : Fin p → Type} [∀ i, Fintype (V i)] (Y : ∀ i, V i → Vec (ZMod 2) s)
    (i : Fin p) :
    let X := fun i v => pad P.f (Fixed.fits fit hs) (Y i v)
    Fintype.card (V i) ≤ Fintype.card (P.code.game X P.enc P.reader).UnitNode := by
  intro X
  let Q := P.code.game X P.enc P.reader
  obtain ⟨z,_⟩ := Finset.card_pos.mp (show 0 < (P.reader.entries (fun _ => 0)).card by
    rw [P.reader.size]
    exact lt_of_lt_of_le (by decide : 0 < 2) P.reader.branching)
  let f : V i → Q.UnitNode := fun v =>
    Ports.stop Q.graph (Protocol.decideAt ⟨i,fun _ _ => z,v⟩) 0
  apply Fintype.card_le_of_injective f
  intro a b h
  simpa [f,Ports.stop,Protocol.decideAt] using h

theorem narrow_window (A : ℝ) (hA : 0 < A) {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      let g := two (A*(lg (lg (4*(p:ℝ))))^2)
      let w := narrow lam p L g
      1 ≤ w ∧ p*L ≤ p^4*w ∧ p*(w:ℝ)*g ≤ L ∧
      ∀ k n : ℕ, 0 < k → 2^L/p ≤ n → lg k ≤ p*w*g → lg k ≤ lam*lg n := by
  have ht : Tendsto (fun v : ℕ => (v:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),loss_le_index hA,
    ht.eventually (eventually_ge_atTop (4/lam))] with p hp hg hpl
  let g := two (A*(lg (lg (4*(p:ℝ))))^2)
  have hd : 4 ≤ lam*p := by rw [mul_comm]; exact (div_le_iff₀ hlam).mp hpl
  filter_upwards [eventually_ge_atTop p,ht.eventually (eventually_ge_atTop (2*lg (2*(p:ℝ)))),
    ht.eventually (eventually_ge_atTop (2*(p:ℝ)*g/lam))] with L hpL hL hLg
  have hfit : 2*(p:ℝ)*g ≤ lam*L := by rw [mul_comm lam]; exact (div_le_iff₀ hlam).mp hLg
  obtain ⟨hw,hs,hb⟩ := fit_narrow hlam hp hd (two_pos _) hg hfit
  refine ⟨hw,hs,hb.trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ) ≤ L/2)).trans
      (by linarith only [Nat.cast_nonneg (α:=ℝ) L])
  · intro k n _ hn hk
    exact hk.trans (hb.trans (mul_le_mul_of_nonneg_left (split_size hp hpL hL hn) hlam.le))

end DirectedSteiner.Fixed
