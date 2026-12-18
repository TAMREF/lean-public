import DirectedSteiner.Fixed.OneSided
import DirectedSteiner.Tradeoff.Algorithm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Section 13 and Appendix C. Uniform asymptotic resource bounds.
The cost includes construction, sixth-power verification, and the
polynomial solver allowance for every carry or weight vector. -/

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Transfer

def width (p G N : ℕ) := Nat.log 2 N / (p*G)
def digits (p N : ℕ) := Nat.clog (p^40) (2*p*N^p+1)
def charge (a C N : ℕ) := N^402 + (N^402)^6 + C*(N^402)^a
def ratio (a : ℕ) (ν : ℝ) (n : ℕ) := (n:ℝ) ^ (1 / (a:ℝ)^(1+ν))

variable {p G a C : ℕ} {ν β : ℝ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem charge_le {N : ℕ} (ha : 6 ≤ a) (hN : C+2 ≤ N) :
    charge a C N ≤ N^(402*a+1) := by
  have hn : 0 < N^402 := pow_pos (by omega) _
  calc
    _ ≤ (N^402)^a + (N^402)^a + C*(N^402)^a :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.le_self_pow (by omega) _)
        (Nat.pow_le_pow_right hn ha)) _
    _ = (N^402)^a * (C+2) := by ring
    _ ≤ (N^402)^a * N := Nat.mul_le_mul_left _ hN
    _ = _ := by rw [← pow_mul,pow_succ]

private theorem polynomial (p : ℕ) : ∀ᶠ l : ℕ in atTop, (l+1)^p ≤ 2^l := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) p (by norm_num : (1:ℝ)<2)).bound
    (by norm_num : (0:ℝ)<1/2)
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop k] with l hl
  have he := hk (l+1) (by omega)
  change ‖((l+1:ℕ):ℝ)^p‖ ≤ 1/2 * ‖(2:ℝ)^(l+1)‖ at he
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),pow_succ] at he
  exact_mod_cast (show ((l+1:ℕ):ℝ)^p ≤ (2:ℝ)^l by linarith)

private theorem digits_le {N : ℕ} (hp : 2 ≤ p) (hN : 2*p+1 ≤ N) :
    digits p N ≤ p * Nat.log 2 N := by
  let l := Nat.log 2 N
  have hl : 1 ≤ l := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have hn : N ≤ 2^(2*l) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
    (Nat.pow_le_pow_right (by decide) (show l+1 ≤ 2*l by omega))
  apply Nat.clog_le_of_le_pow
  calc
    2*p*N^p+1 ≤ 2*p*N^p+N^p := Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
    _ = (2*p+1)*N^p := by ring
    _ ≤ N*N^p := Nat.mul_le_mul_right _ hN
    _ = N^(p+1) := (pow_succ' _ _).symm
    _ ≤ (2^(2*l))^(2*p) := (Nat.pow_le_pow_left hn _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = (2^4)^(p*l) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ (p^40)^(p*l) := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hp 4).trans
      (Nat.pow_le_pow_right (by omega) (by decide))) _

private theorem gap_le {n w : ℕ} (ha : 6 ≤ a) (hν : 0 < ν)
    (hgap : 804*(p:ℝ)*G < (a:ℝ)^(1+ν)) (hw : 2*(3*(p+1))+2 ≤ w)
    (hn : n ≤ (2^((w+1)*(p*G)))^402) :
    3*((p:ℝ)+1)*ratio a ν n < 2^w := by
  have hden : 0 < (a:ℝ)^(1+ν) :=
    zero_lt_one.trans_le (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ a by omega))
      (by linarith))
  have hr : ratio a ν n ≤ two (((w:ℝ)+1)/2) := by
    have hnb : (n:ℝ) ≤ two (((w:ℝ)+1)*(p*G:ℝ)) ^ 402 := by
      rw [show ((w:ℝ)+1)*(p*G:ℝ) = (↑((w+1)*(p*G):ℕ):ℝ) by push_cast; rfl,two_nat]
      exact_mod_cast hn
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hnb
      (show 0 ≤ 1/(a:ℝ)^(1+ν) by positivity)).trans
    rw [two_pow]
    unfold two
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [← mul_div_assoc,div_le_iff₀ hden]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hgap.le (show 0 ≤ (w:ℝ)+1 by positivity)]
  have hc : 3*((p:ℝ)+1) ≤ two (↑(3*(p+1):ℕ)) := by
    rw [two_nat]
    exact_mod_cast (Nat.lt_two_pow_self (n:=3*(p+1))).le
  calc
    _ ≤ two (↑(3*(p+1):ℕ)) * two (((w:ℝ)+1)/2) :=
      mul_le_mul hc hr (by unfold ratio; positivity) (two_nonneg _)
    _ = two (↑(3*(p+1):ℕ) + ((w:ℝ)+1)/2) := (two_add ..).symm
    _ < two w := by
      apply two_mono
      have hw' : (2:ℝ)*(↑(3*(p+1):ℕ))+2 ≤ w := by exact_mod_cast hw
      linarith
    _ = _ := two_nat w

theorem parameters (hν : 0 < ν) (hβ : 0 < β) :
    ∀ᶠ a : ℕ in atTop, ∃ p : ℕ, Even p ∧ 6 ≤ a ∧ 2412*a ≤ p ∧
      804*(a:ℝ) < β*p ∧
      ∀ G : ℕ, 1 ≤ G → (G:ℝ) ≤ (p:ℝ)^(ν/2) →
        804*(p:ℝ)*G < (a:ℝ)^(1+ν) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2412 (804/β))
  let k := 2*q
  have hqk : (q:ℝ) ≤ k := by exact_mod_cast (show q ≤ k by unfold k; omega)
  have hk : 2412 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hq.le).trans hqk
  have hkβ : 804 < β * k := by
    rw [mul_comm]
    exact (div_lt_iff₀ hβ).mp (((le_max_right _ _).trans_lt hq).trans_le hqk)
  have ht := (tendsto_rpow_atTop (show 0 < ν/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (6:ℕ),
    ht.eventually (eventually_gt_atTop (804*(k:ℝ)*(k:ℝ)^(ν/2)))] with a ha hpow
  change 804*(k:ℝ)*(k:ℝ)^(ν/2) < (a:ℝ)^(ν/2) at hpow
  have hap : (0:ℝ) < a := by positivity
  refine ⟨k*a,⟨q*a,by unfold k; ring⟩,ha,Nat.mul_le_mul_right _ hk,?_,?_⟩
  · rw [Nat.cast_mul,← mul_assoc]
    exact mul_lt_mul_of_pos_right hkβ hap
  · intro G _ hG
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] at hG
    rw [Nat.cast_mul]
    calc
      _ ≤ 804*((k:ℝ)*a)*((k:ℝ)^(ν/2)*(a:ℝ)^(ν/2)) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (804*(k:ℝ)*(k:ℝ)^(ν/2)) * (a * (a:ℝ)^(ν/2)) := by ring
      _ < (a:ℝ)^(ν/2) * (a * (a:ℝ)^(ν/2)) := mul_lt_mul_of_pos_right hpow (by positivity)
      _ = _ := by
        rw [mul_left_comm,← Real.rpow_add hap,Real.rpow_add hap 1,Real.rpow_one,
          show ν/2+ν/2=ν by ring]

theorem fit (hp : 2 ≤ p) (hG : 1 ≤ G) (hG' : G ≤ p)
    (ha : 6 ≤ a) (hν : 0 < ν) (hgap : 804*(p:ℝ)*G < (a:ℝ)^(1+ν)) :
    ∀ᶠ N : ℕ in atTop,
      0 < width p G N ∧ 2^(p * width p G N * G) ≤ N ∧
      digits p N ≤ p^4 * width p G N ∧ p * Nat.log 2 N ≤ p^4 * width p G N ∧
      ∀ n : ℕ, n ≤ N^402 → 3*((p:ℝ)+1)*ratio a ν n < 2^(width p G N) := by
  let k := 2*(3*(p+1))+2
  filter_upwards [eventually_ge_atTop (2*p+1),
    eventually_ge_atTop (2^(k*(p*G)) : ℕ)] with N hN hlarge
  let l := Nat.log 2 N
  let w := width p G N
  have hq : 0 < p*G := by positivity
  have hw : k ≤ w := (Nat.le_div_iff_mul_le hq).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge)
  have hw₀ : 0 < w := by unfold k at hw; omega
  have hl : l+1 ≤ (w+1)*(p*G) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ l hq
  have hfit : p*l ≤ p^4*w := by
    calc
      _ ≤ p*((w+1)*(p*G)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ p*((p*w)*(p*p)) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul_left _ hG')
      _ = _ := by ring
  refine ⟨hw₀,?_,(digits_le hp hN).trans hfit,hfit,?_⟩
  · have h : w*(p*G) ≤ l := Nat.div_mul_le_self _ _
    rw [show p * width p G N * G = w*(p*G) by change p*w*G = _; ring]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_log_le_self _ (by omega))
  · intro n hn
    apply gap_le (w:=w) ha hν hgap hw
    have hu : N ≤ 2^((w+1)*(p*G)) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
        (Nat.pow_le_pow_right (by decide) hl)
    have lift (e : ℕ) : n ≤ N^e → n ≤ (2^((w+1)*(p*G)))^e :=
      fun h => h.trans (Nat.pow_le_pow_left hu e)
    exact lift 402 hn

theorem integer_time (hp : 2412*a ≤ p) (ha : 6 ≤ a) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2*p*N^p < (p^40)^(digits p N) ∧
      (Fintype.card (Integer.Trial p (digits p N)) * charge a C N)^3 ≤ N^p := by
  filter_upwards [eventually_ge_atTop (C+2),eventually_ge_atTop ((2*p+1)^3)] with N hN hn
  have hn' : 0 < N := by omega
  have hpow := hn.trans (Nat.le_self_pow (by omega : p ≠ 0) N)
  obtain ⟨hd,htr⟩ := Integer.trial_bound (by omega : 2 ≤ p) (by omega : 2 ≤ N) hpow
  refine ⟨hd,?_⟩
  apply (Nat.pow_le_pow_iff_left (n:=10) (by decide)).mp
  rw [← pow_mul,mul_pow]
  calc
    _ ≤ N^p * (N^(402*a+1))^30 := Nat.mul_le_mul htr (Nat.pow_le_pow_left (charge_le ha hN) _)
    _ = N^(p + (402*a+1)*30) := by rw [← pow_mul,← pow_add]
    _ ≤ (N^p)^10 := by rw [← pow_mul]; exact Nat.pow_le_pow_right hn' (by omega)

theorem syndrome_time (hp : 2 ≤ p) (ha : 6 ≤ a) (hβ : 804*(a:ℝ) < β*p) (C : ℕ) :
    ∀ᶠ s : ℕ in atTop,
      let l := (s+p-1)/p
      ∀ (g : Fin s → Fin p) (v : ℕ), (∀ i, (Syndrome.part g i).card ≤ l) →
        ((Syndrome.weights g v).card : ℝ) * charge a C (2^l) ≤ two (β*s) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (polynomial p)
  filter_upwards [eventually_ge_atTop (3*p),
    eventually_ge_atTop ((k+C+2)*p)] with s hs hlarge
  intro l g v hparts
  have hl : k+C+2 ≤ l := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega)
  have hN : C+2 ≤ 2^l := le_trans (by omega : C+2 ≤ l) Nat.lt_two_pow_self.le
  have hw : (Syndrome.weights g v).card ≤ 2^l :=
    (Syndrome.enumeration g v l hparts).1.trans (hk l (by omega))
  have hc : (Syndrome.weights g v).card * charge a C (2^l) ≤ 2^(l*(402*a+2)) := by
    apply (Nat.mul_le_mul hw (charge_le ha hN)).trans_eq
    rw [← pow_succ',← pow_mul]
  have hu : 3*(l*p) ≤ 4*s := by
    have ht : l*p ≤ s+p-1 := Nat.div_mul_le_self _ _
    omega
  have hu' : (3:ℝ)*(l*p:ℝ) ≤ 4*s := by exact_mod_cast hu
  apply le_trans (b:=two (↑(l*(402*a+2):ℕ)))
  · rw [two_nat]
    exact_mod_cast hc
  · apply two_mono.monotone
    push_cast
    apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ) by positivity)
    have ha' : (6:ℝ) ≤ a := by exact_mod_cast ha
    have hb := mul_le_mul_of_nonneg_right hβ.le (show (0:ℝ) ≤ s by positivity)
    have ht := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 402*(a:ℝ)+2 by positivity)
    linarith only [hb,ht,mul_le_mul_of_nonneg_right ha' (show (0:ℝ) ≤ s by positivity),
      Nat.cast_nonneg (α:=ℝ) s]

end DirectedSteiner.Fixed.Transfer
