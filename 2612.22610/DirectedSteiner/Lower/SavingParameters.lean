import DirectedSteiner.Lower.SavingClaims
import DirectedSteiner.Lower.WideSystem
import DirectedSteiner.Decoding.FastSupply

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open Decoding.Fast

set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 32768

private theorem saving_envelope {D : ℕ} (hd : 1 ≤ D) {x : ℝ} (hx : 2 ≤ x) :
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

private theorem saving_scale {E ε x : ℝ} (hE : 10000000000 ≤ E) (hx : 2 ≤ x)
    (he : 0 < ε) (heu : ε ≤ 1/4) (hbig : E^15 < ε*x) :
    ∃ p : ℕ, (p:ℝ)*E^3 ≤ x ∧ x ≤ 2*(p:ℝ)*E^3 ∧ E^10 ≤ ε*p ∧ x^2 ≤ (p:ℝ)^3 := by
  have h1 : 1 ≤ E := by linarith
  have h0 : 0 < E := by linarith
  have hsmall : E^3 ≤ x := calc
    _ ≤ E^15 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ ε*x := hbig.le
    _ ≤ _ := mul_le_of_le_one_left (by linarith) (by linarith)
  have hdiv : 1 ≤ x/E^3 := (le_div_iff₀ (by positivity)).mpr (by rwa [one_mul])
  let p := ⌊x/E^3⌋₊
  have hlo : (p:ℝ)*E^3 ≤ x :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (zero_le_one.trans hdiv))
  have hhi : x ≤ 2*(p:ℝ)*E^3 := (div_le_iff₀ (by positivity)).mp (Tradeoff.round_down hdiv)
  have heps : E^10 ≤ ε*p := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*E^3)
    calc
      _ ≤ E^10 * (E^2*E^3) := by
        have h : 2 ≤ E^2 := (by linarith : 2 ≤ E).trans (le_self_pow₀ h1 (by decide))
        gcongr
      _ = E^15 := by ring
      _ ≤ ε*x := hbig.le
      _ ≤ _ := (mul_le_mul_of_nonneg_left hhi he.le).trans_eq (by ring)
  refine ⟨p,hlo,hhi,heps,?_⟩
  have hp : 4 * E^6 ≤ (p:ℝ) := calc
    _ ≤ E*E^6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = E^7 := by ring
    _ ≤ E^10 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ ε*p := heps
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith)
  calc
    _ ≤ (2*(p:ℝ)*E^3)^2 := pow_le_pow_left₀ (by linarith) hhi _
    _ = 4*E^6*(p:ℝ)^2 := by ring
    _ ≤ (p:ℝ)*(p:ℝ)^2 := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

private theorem saving_round {E ε : ℝ} {p l : ℕ}
    (hE : 10000000000 ≤ E) (hlE : (l:ℝ) ≤ E) (hl : 16 ≤ l) (heps : E^10 ≤ ε*p) :
    ∃ k : ℕ, 2 ≤ k ∧ 8*l*(4*l) ≤ k ∧
      65536*(l:ℝ)*k ≤ ε*p ∧ ε*p ≤ 131072*(l:ℝ)*k := by
  have h1 : 1 ≤ E := by linarith
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  have hl0 : 0 < (l:ℝ) := by linarith
  have hlarge : 10000000000*(l:ℝ)^3 ≤ ε*p := calc
    _ ≤ E*E^3 := by gcongr
    _ = E^4 := by ring
    _ ≤ E^10 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ _ := heps
  let k := ⌊ε*p/(65536*l)⌋₊
  have hlpow := le_self_pow₀ hl' (by decide : 3 ≠ 0)
  have hdiv : 1 ≤ ε*p/(65536*l) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hlarge,hlpow,hl'])
  have hlo : 65536*(l:ℝ)*k ≤ ε*p := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (zero_le_one.trans hdiv))
  have hhi : ε*p ≤ 131072*(l:ℝ)*k :=
    ((div_le_iff₀ (by positivity)).mp (Tradeoff.round_down hdiv)).trans_eq (by ring)
  have hk : 8*l*(4*l) ≤ k := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 131072*l)
    push_cast
    linarith only [hhi,hlarge,show 0 ≤ (l:ℝ)^3 by positivity]
  exact ⟨k,le_trans (by nlinarith : 2 ≤ 8*l*(4*l)) hk,hk,hlo,hhi⟩

private theorem wide_budget {p l k : ℕ} (hl : 16 ≤ l) (hp : p ≤ 2^l) :
    4*(p*(4*l))*(128*k)^l ≤ (1024*k)^l := by
  have hfit : 4*(p*(4*l)) ≤ 8^l := calc
    _ = 16*p*l := by ring
    _ ≤ 2^l*2^l*2^l := Nat.mul_le_mul
      (Nat.mul_le_mul (by have := Nat.lt_two_pow_self (n:=l); omega) hp) Nat.lt_two_pow_self.le
    _ = _ := by rw [← mul_pow,← mul_pow]; rfl
  apply (Nat.mul_le_mul_right _ hfit).trans_eq
  rw [← mul_pow]
  ring

private theorem saving_rank {p Γ l t : ℕ} (hΓ : Γ ≤ p^3) (ht : 64*t ≤ p)
    (hl : 16 ≤ l) (hlp : 1000*l ≤ p) (hp : p ≤ 2^l) :
    t * (max 65536 ⌈2*(p:ℝ)*((Γ:ℝ)-1)*2^t⌉₊)^8 ≤ 2^p := by
  have hfactor : max 65536 ⌈2*(p:ℝ)*((Γ:ℝ)-1)*2^t⌉₊ ≤ 2^(1+l+3*l+t) := by
    refine max_le (by
      rw [show 65536 = (2:ℕ)^16 by decide]
      exact Nat.pow_le_pow_right (by decide) (by omega)) (Nat.ceil_le.mpr ?_)
    have hg : Γ ≤ 2^(3*l) := hΓ.trans ((Nat.pow_le_pow_left hp 3).trans_eq
      (by rw [← pow_mul,mul_comm l]))
    have hn : 2*p*Γ*2^t ≤ (2:ℕ)^(1+l+3*l+t) := by
      rw [pow_add,pow_add,pow_add,pow_one]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hg)
    apply le_trans _ (Nat.cast_le.mpr hn)
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have ht' : t ≤ 2^l := le_trans (by omega : t ≤ p) hp
  apply (Nat.mul_le_mul ht' (Nat.pow_le_pow_left hfactor 8)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem saving_n {E : ℝ} {p n l e : ℕ} (hn : 0 < n)
    (hE : 10000000000 ≤ E) (hl : (l:ℝ) ≤ E) (he : (e:ℝ) ≤ E)
    (hp : (p:ℝ)*E^3 ≤ lg n) :
    2^((p*(4*l*(4*l)) + p*(5*l)*e)*201) ≤ n := by
  have hE' : 0 < E := by linarith
  have hexp : (↑((p*(4*l*(4*l)) + p*(5*l)*e)*201:ℕ):ℝ) ≤ lg n := by
    push_cast
    calc
      _ ≤ ((p:ℝ)*(4*E*(4*E)) + p*(5*E)*E)*201 := by gcongr
      _ = (p:ℝ)*E^2*4221 := by ring
      _ ≤ (p:ℝ)*E^2*E := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (p:ℝ)*E^3 := by ring
      _ ≤ _ := hp
  have h := (two_le (by positivity : 0 < (n:ℝ))).mpr hexp
  rw [two_nat] at h
  exact_mod_cast h

private theorem saving_goal {E ε x : ℝ} {p k l : ℕ}
    (he : 0 < ε) (hx : 2 ≤ x) (hE : 10000000000 ≤ E) (hl : (l:ℝ) ≤ E)
    (hhi : x ≤ 2*(p:ℝ)*E^3) (hk : ε*p ≤ 131072*(l:ℝ)*k) :
    ε*x^2/E^15 ≤ (p:ℝ)*k/2000 := by
  have hE' : 0 < E := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ ε*(2*(p:ℝ)*E^3)^2*2000 := by gcongr
    _ = ε*p * (8000*p*E^6) := by ring
    _ ≤ 131072*(l:ℝ)*k * (8000*p*E^6) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ 131072*E*k * (8000*p*E^6) := by gcongr
    _ = (p:ℝ)*k*E^7*1048576000 := by ring
    _ ≤ (p:ℝ)*k*E^7*E^8 := mul_le_mul_of_nonneg_left
      ((show 1048576000 ≤ E by linarith).trans (le_self_pow₀ (by linarith) (by decide)))
      (by positivity)
    _ = _ := by ring

theorem saving_parameters {D : ℕ} (hd : 1 ≤ D) (s₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (Γ : ℕ) (ε : ℝ),
      0 < ε → ε ≤ 1/4 → 2 ≤ Γ → (Γ:ℝ) ≤ (lg n)^2 →
      let goal := ε*(lg n)^2 / two (C*(lg (lg (4*lg n)))^2)
      goal ≤ lg n ∨
      ∃ p b a q k t l U : ℕ,
        0 < a ∧ 0 < q ∧ 2*k ≤ q ∧ 2 ≤ k ∧
        4*(p*b)*(128*k)^a ≤ q^a ∧ 8*a*b ≤ k ∧ t ≤ p ∧ p ≤ 2^l ∧
        4*a*q + l*t < t*b ∧ 2000 ≤ p ∧ k ≤ 4*a*q ∧
        4*a*q ≤ p ∧ 4*a*q ≤ 2^(p/1000) ∧ (t:ℝ) ≤ ε/2*p ∧ 12 ≤ ε*p ∧
        Γ*p^2 ≤ 2^U ∧
        4*a*q * (max 65536 ⌈2*(p:ℝ)*((Γ:ℝ)-1)*2^(4*a*q)⌉₊)^8 ≤ 2^p ∧
        0 < U ∧ s₁ ≤ p*p*p ∧ 2^((p*(4*a*b) + p*U*expense D (p*p*p))*201) ≤ n ∧
        goal ≤ (p:ℝ)*k / 2000 := by
  let c : ℝ := 10+9*(D:ℝ)
  have ht : Tendsto (fun n : ℕ => lg n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => (SAT.bits ⌈lg n⌉₊ : ℝ)) atTop atTop :=
    SAT.bits_top.comp (tendsto_nat_ceil_atTop.comp ht)
  refine ⟨15*c,by unfold c; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop 2),
    hb.eventually (eventually_ge_atTop (10000000000 + (s₁:ℝ)))] with n hn hx hb'
  intro Γ ε he heu _ hΓ goal
  let x := lg n
  let y := (lg (lg (4*x)))^2
  let E := two (c*y)
  let l := SAT.bits ⌈x⌉₊
  have hx' : 2 ≤ x := hx
  have hEpow : two (15*c*y) = E^15 := by
    unfold E
    rw [two_pow]
    congr 1
    push_cast
    ring
  have hgoal : goal = ε*x^2/E^15 := by
    unfold goal
    rw [← hEpow]
  by_cases hsmall : ε*x ≤ E^15
  · left
    rw [hgoal]
    apply (div_le_iff₀ (pow_pos (two_pos _) 15)).mpr
    exact (show ε*x^2 = ε*x*x by ring).trans_le
      ((mul_le_mul_of_nonneg_right hsmall (by linarith : 0 ≤ x)).trans_eq (mul_comm ..))
  right
  obtain ⟨hE1,hlE,hcost⟩ := saving_envelope hd hx'
  change (l:ℝ) ≤ E at hlE
  change 10000000000 + (s₁:ℝ) ≤ l at hb'
  have hE : 10000000000 ≤ E := by linarith only [hlE,hb',Nat.cast_nonneg (α:=ℝ) s₁]
  have hl : 16 ≤ l := by
    exact_mod_cast (show (16:ℝ) ≤ l by linarith only [hb',Nat.cast_nonneg (α:=ℝ) s₁])
  have hsl : s₁ ≤ l := by exact_mod_cast (show (s₁:ℝ) ≤ l by linarith)
  obtain ⟨p,hlo,hhi,heps,hpow⟩ := saving_scale hE hx' he heu (lt_of_not_ge hsmall)
  obtain ⟨k,hk,hkl,hklo,hkhi⟩ := saving_round hE hlE hl heps
  have hE' : 1 ≤ E := hE1
  have hlp : 1000*l ≤ p := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ E*E := mul_le_mul (by linarith only [hE]) hlE (by positivity) (by linarith)
      _ = E^2 := (sq E).symm
      _ ≤ E^10 := pow_le_pow_right₀ hE' (by decide)
      _ ≤ ε*p := heps
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith)
  have hp : 2000 ≤ p := by omega
  have hpc : p ≤ ⌈x⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hE')).trans
      (hlo.trans (Nat.le_ceil x))
  have hpl : p ≤ 2^l := le_trans (by omega : p ≤ 4*⌈x⌉₊) (SAT.order_lower _)
  let q := 1024*k
  let t := 4*l*q
  have hq : 0 < q := by unfold q; omega
  have ht0 : 0 < t := by unfold t; positivity
  have hte : 16*(t:ℝ) ≤ ε*p := by
    unfold t q
    push_cast
    linarith only [hklo]
  have htp : 64*t ≤ p := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [hte,mul_le_mul_of_nonneg_right heu (Nat.cast_nonneg (α:=ℝ) p)]
  have hΓ' : Γ ≤ p^3 := by exact_mod_cast hΓ.trans hpow
  refine ⟨p,4*l,l,q,k,t,l,5*l,by omega,hq,by unfold q; omega,hk,wide_budget hl hpl,
    hkl,by omega,hpl,?_,hp,?_,?_,?_,?_,?_,?_,saving_rank hΓ' htp hl hlp hpl,by omega,
    ?_,?_,?_⟩
  · change t + l*t < t*(4*l)
    nlinarith only [hl,ht0,mul_le_mul_of_nonneg_right hl ht0.le]
  · change k ≤ t
    exact (by unfold q; omega : k ≤ q).trans (Nat.le_mul_of_pos_left q (by omega))
  · change t ≤ p
    omega
  · change t ≤ 2^(p/1000)
    apply (le_trans (by omega : t ≤ p) hpl).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · linarith only [hte,Nat.cast_nonneg (α:=ℝ) t]
  · have h := le_self_pow₀ hE' (by decide : 10 ≠ 0)
    linarith only [heps,h,hE]
  · apply (Nat.mul_le_mul hΓ' (le_refl _)).trans
    rw [← pow_add]
    exact (Nat.pow_le_pow_left hpl 5).trans_eq (by rw [← pow_mul,mul_comm l])
  · apply le_trans (by omega : s₁ ≤ p)
    exact (Nat.le_mul_of_pos_right p (by omega : 0 < p)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  · have hsz : p*p*p ≤ ⌈x⌉₊^3 := (Nat.mul_le_mul (Nat.mul_le_mul hpc hpc) hpc).trans_eq (by ring)
    have he' := hcost (p*p*p) (by positivity) hsz
    have he'' : (expense D (p*p*p):ℝ) ≤ E :=
      (Nat.cast_le.mpr (le_max_right 256 _)).trans he'
    exact saving_n hn hE hlE he'' hlo
  · rw [hgoal]
    exact saving_goal he hx' hE hlE hhi hkhi

end DirectedSteiner.Lower
