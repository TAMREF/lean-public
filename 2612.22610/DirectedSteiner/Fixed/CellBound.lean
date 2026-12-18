import DirectedSteiner.Fixed.Design
import DirectedSteiner.SAT.Asymptotic

/-! Counting the address bits and answer bits of a bounded design. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Binary.Design

def widthAt (j : ℕ) : ℕ := 2^(j+1)-1
def capAt (j : ℕ) : ℕ := 64*(j+1)
def budget (j : ℕ) : ℕ := (1+2*widthAt j)^capAt j
def psiOne (M : ℕ) : ℝ := (lg (lg (4*(M:ℝ))))^2

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

private theorem budget_size (j : ℕ) :
    1+2*budget j ≤ 2^(2+(j+2)*capAt j) := by
  have hb : 0 < budget j := by unfold budget; positivity
  have hw : 1+2*widthAt j ≤ 2^(j+2) := by
    unfold widthAt
    rw [pow_succ _ (j+1)]
    have : 0 < (2:ℕ)^(j+1) := by positivity
    omega
  calc
    _ ≤ 2^2*budget j := by omega
    _ ≤ 2^2*(2^(j+2))^capAt j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = _ := by rw [← pow_mul,← pow_add]

private theorem stage_size {M : ℕ} (hM : 2 ≤ M) :
    2+((Nat.clog 2 (SAT.bits M):ℝ)+2)*(64*((Nat.clog 2 (SAT.bits M):ℝ)+1)) ≤
      2000*psiOne M := by
  let a := lg (4*(M:ℝ))
  have h : (2:ℝ) ≤ M := by exact_mod_cast hM
  have h4 : two 2 = 4 := by rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]; norm_num
  have ha : 2 ≤ a := by
    apply (two_le (by linarith : 0 < 4*(M:ℝ))).mp
    rw [h4]
    linarith
  have hl := Encoding.log_one ha
  have hb := SAT.bits_lower (show 0 < M by omega)
  have hc : (SAT.bits M:ℝ) ≤ 4*a :=
    (SAT.bits_log hM).trans (mul_le_mul_of_nonneg_left
      (log_mono (by positivity) (by linarith : (M:ℝ) ≤ 4*M)) (by norm_num))
  have hd : lg (SAT.bits M) ≤ 2 + lg a := by
    apply (log_mono (by positivity) hc).trans_eq
    rw [← h4]
    exact (Real.logb_mul (two_pos _).ne' (by linarith : a ≠ 0)).trans
      (congrArg (· + lg a) (log_two _))
  let j := Nat.clog 2 (SAT.bits M)
  have hj : (j:ℝ) ≤ 3+lg a := by
    unfold j
    linarith only [SAT.clog_real hb,hd]
  change 2+((j:ℝ)+2)*(64*((j:ℝ)+1)) ≤ 2000*(lg a)^2
  calc
    _ ≤ 2+(6*lg a)*(64*(5*lg a)) := by
      gcongr <;> linarith only [hj,hl]
    _ ≤ _ := by nlinarith only [hl]

theorem cell_bound {I U : Type} [Fintype I] [Fintype U] {d : ℕ}
    (s : U → Finset I) (hi : Function.Injective s) (hh : ∀ u, (s u).card ≤ d) :
    Fintype.card (Cell s) ≤ (1 + 2*Fintype.card I)^d := by
  let e (u : U) : ↥(s u) ↪ Fin d := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact hh u))
  let enc (c : Cell s) : Fin d → Option (I × Bit) :=
    Function.extend (e c.1) (fun i => some (i.val,c.2 i)) (fun _ => none)
  have read (c : Cell s) (i : s c.1) :
      enc c (e c.1 i) = some (i.val,c.2 i) :=
    (e c.1).injective.extend_apply _ _ i
  have sub (c a : Cell s) (h : enc c = enc a) : s c.1 ⊆ s a.1 := by
    intro i hi
    have hm := read c ⟨i,hi⟩
    rw [h] at hm
    unfold enc Function.extend at hm
    split at hm
    · rename_i he
      have heq : (Classical.choose he).val = i := congrArg Prod.fst (Option.some.inj hm)
      exact heq ▸ (Classical.choose he).property
    · contradiction
  have hinj : Function.Injective enc := by
    rintro ⟨u,f⟩ ⟨v,g⟩ h
    have huv : u = v := hi (Finset.Subset.antisymm (sub _ _ h) (sub _ _ h.symm))
    subst v
    have hfg : f = g := by
      funext i
      have hm := read ⟨u,f⟩ i
      rw [h] at hm
      exact congrArg Prod.snd (Option.some.inj (hm.symm.trans (read ⟨u,g⟩ i)))
    rw [hfg]
  apply (Fintype.card_le_of_injective enc hinj).trans_eq
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,ZMod.card,
    mul_comm (Fintype.card I),add_comm]

theorem choose_stage :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      ∃ j : ℕ, M ≤ 2^widthAt j ∧ (↑(1+2*budget j:ℕ):ℝ) ≤ two (C * psiOne M) := by
  refine ⟨2000,by norm_num,?_⟩
  intro M hM
  let j := Nat.clog 2 (SAT.bits M)
  have hj : SAT.bits M ≤ 2^j := Nat.le_pow_clog (by decide) _
  have hw : SAT.bits M ≤ widthAt j := by
    unfold widthAt
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  refine ⟨j,((show M ≤ 4*M by omega).trans (SAT.order_lower M)).trans
    (Nat.pow_le_pow_right (by decide) hw),?_⟩
  apply (Nat.cast_le.mpr (budget_size j)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat]
  apply two_mono.monotone
  unfold capAt j
  push_cast
  exact stage_size hM

end DirectedSteiner.Fixed.Binary.Design
