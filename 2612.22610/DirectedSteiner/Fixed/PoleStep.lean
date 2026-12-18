import DirectedSteiner.Fixed.Residues

/-! Moving finite poles through the recursive trace equation. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical

variable {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {q : ℕ}

def orderUnit (U : Subalgebra K A) (x : A) : Prop :=
  x ∈ U ∧ ∃ y ∈ U, x*y = 1

def smallAt (q : ℕ) (U : Subalgebra K A) (x : A) : Prop :=
  x ∈ U ∧ orderUnit U (x^(q-1)+1)

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

omit [IsDomain A] in
private theorem unit_mul {U : Subalgebra K A} {x y : A} (hx : orderUnit U x)
    (hy : orderUnit U y) : orderUnit U (x*y) := by
  obtain ⟨hx,b,hb,he⟩ := hx
  obtain ⟨hy,c,hc,hf⟩ := hy
  exact ⟨U.mul_mem hx hy,b*c,U.mul_mem hb hc,by rw [mul_mul_mul_comm,he,hf,mul_one]⟩

omit [IsDomain A] in
private theorem unit_pow {U : Subalgebra K A} {x : A} (hx : orderUnit U x)
    (n : ℕ) : orderUnit U (x^n) := by
  obtain ⟨hx,b,hb,he⟩ := hx
  exact ⟨U.pow_mem hx n,b^n,U.pow_mem hb n,by rw [← mul_pow,he,one_pow]⟩

omit [IsDomain A] in
private theorem unit_first {U : Subalgebra K A} {x y : A} (hx : x ∈ U) (hy : y ∈ U)
    (h : orderUnit U (x*y)) : orderUnit U x := by
  obtain ⟨_,b,hb,he⟩ := h
  exact ⟨hx,y*b,U.mul_mem hy hb,by rw [← mul_assoc,he]⟩

omit [IsDomain A] in
private theorem mem_cancel {U : Subalgebra K A} {x y : A} (hx : orderUnit U x)
    (h : x*y ∈ U) : y ∈ U := by
  obtain ⟨_,b,hb,he⟩ := hx
  have hr := U.mul_mem h hb
  rwa [mul_comm x y,mul_assoc,he,mul_one] at hr

omit [IsDomain A] in
private theorem trace_factor (hq : 2 ≤ q) (x : A) : x^q+x = x*(x^(q-1)+1) := by
  rw [mul_add,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q),mul_one]

private theorem from_trace (hq : 2 ≤ q) {x v b : A} (hb : v*b = 1)
    (ht : (x^q+x)*(v^q+v) = v^(q+1)) :
    (x^q+x)*(v^(q-1)+1) = v^q ∧ (x^q+x)*(b^q+b) = 1 := by
  have hv := (IsUnit.of_mul_eq_one _ hb).ne_zero
  constructor
  · apply mul_right_cancel₀ hv
    rw [mul_assoc,mul_comm _ v,← trace_factor hq,ht,pow_succ]
  · apply mul_right_cancel₀ (pow_ne_zero (q+1) hv)
    have he : (b^q+b)*v^(q+1) = v^q+v := by
      rw [add_mul]
      have hqv : b^q*v^(q+1) = v := by
        rw [pow_succ,← mul_assoc,← mul_pow,mul_comm b v,hb,one_pow,one_mul]
      rw [hqv,pow_succ',← mul_assoc,mul_comm b v,hb,one_mul,add_comm]
    rw [mul_assoc,he,ht,one_mul]

omit [IsDomain A] in
private theorem pow_diff {U : Subalgebra K A} {x y : A} (hx : x ∈ U) (hy : y ∈ U)
    (n : ℕ) : ∃ w ∈ U, x^n-y^n = (x-y)*w := by
  exact ⟨∑ i ∈ range n, x^i*y^(n-1-i),U.sum_mem
    (fun i _ => U.mul_mem (U.pow_mem hx i) (U.pow_mem hy _)),by
      rw [mul_comm,geom_sum₂_mul]⟩

theorem first_offset (hq : 2 ≤ q) (hpow : ∀ x y : A, (x+y)^q = x^q+y^q)
    (U : Subalgebra K A) (x v b a α : A)
    (hx : orderUnit U x) (hu : smallAt q U (x-α)) (hv : smallAt q U v)
    (hα : α^q+α = 0) (hβ : (α^(q+1))^q = α^(q+1)) (hb : v*b = 1)
    (ht : (x^q+x)*(v^q+v) = v^(q+1)) (ha : a*(x^q+x) = x^(q+1)) :
    orderUnit U (v^q * a) ∧ a - ((α^(q+1)*b)^q + α^(q+1)*b) ∈ U := by
  obtain ⟨hvq,hinv⟩ := from_trace hq hb ht
  constructor
  · rw [← hvq,mul_comm (x^q+x),mul_assoc,mul_comm _ a,ha]
    exact unit_mul hv.2 (unit_pow hx _)
  · have hsub : x^q+x = (x-α)*((x-α)^(q-1)+1) := by
      rw [← trace_factor hq]
      calc
        _ = ((x-α)+α)^q + ((x-α)+α) := by rw [sub_add_cancel]
        _ = _ := by rw [hpow,add_add_add_comm,hα,add_zero]
    have hne : x-α ≠ 0 := by
      intro h
      rw [hsub,h,zero_mul,zero_mul] at hinv
      exact zero_ne_one hinv
    have hαU : α ∈ U := by simpa only [sub_sub_cancel] using U.sub_mem hx.1 hu.1
    obtain ⟨w,hw,he⟩ := pow_diff hx.1 hαU (q+1)
    apply mem_cancel hu.2
    suffices ((x-α)^(q-1)+1)*(a-((α^(q+1)*b)^q+α^(q+1)*b)) = w by rwa [this]
    apply mul_left_cancel₀ hne
    rw [← mul_assoc,← hsub,mul_sub,mul_comm _ a,ha,mul_pow,hβ,← mul_add,
      mul_left_comm _ (α^(q+1)),hinv,mul_one,he]

theorem descend_offset (hq : 2 ≤ q) (U : Subalgebra K A) (x v b c a β : A)
    (hx : smallAt q U x) (hv : smallAt q U v) (hβ : β ∈ U) (hfix : β^q = β)
    (hb : v*b = 1) (hc : x*c = 1) (ht : (x^q+x)*(v^q+v) = v^(q+1))
    (ha : orderUnit U (x*a)) (he : a - β*c ∈ U) :
    orderUnit U (v^q * a) ∧ a - ((β*b)^q + β*b) ∈ U := by
  obtain ⟨hvq,hinv⟩ := from_trace hq hb ht
  constructor
  · rw [← hvq,trace_factor hq x,mul_comm _ (v^(q-1)+1),mul_assoc,
      mul_comm x (x^(q-1)+1),mul_assoc]
    exact unit_mul hv.2 (unit_mul hx.2 ha)
  · have hn := (IsUnit.of_mul_eq_one _ hc).ne_zero
    have hh : c - (b^q+b) ∈ U := by
      apply mem_cancel hx.2
      suffices (x^(q-1)+1)*(c-(b^q+b)) = x^(q-2) by
        rw [this]; exact U.pow_mem hx.1 _
      apply mul_left_cancel₀ hn
      rw [mul_sub,mul_sub,← mul_assoc _ _ (b^q+b),← trace_factor hq,hinv,
        mul_left_comm x _ c,hc,mul_one,add_sub_cancel_right,← pow_succ']
      congr 1
      omega
    rw [mul_pow,hfix,← mul_add]
    convert U.add_mem he (U.mul_mem hβ hh) using 1
    ring

theorem emerge (hq : 2 ≤ q) (U : Subalgebra K A) (x s a : A)
    (hx : s*x ∈ U) (hs : s ∈ U) (hu : orderUnit U (s^q * (x^q+x)))
    (ha : a*(x^q+x) = x^(q+1)) :
    orderUnit U (s*a) ∧ a-x ∈ U := by
  have hx' : orderUnit U (s*x) := by
    apply unit_first hx (U.add_mem (U.pow_mem hx (q-1)) (U.pow_mem hs (q-1)))
    rw [mul_add,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q),mul_pow,
      mul_comm _ (s^(q-1)),← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q),
      ← mul_add]
    exact hu
  constructor
  · obtain ⟨ht,b,hb,hbi⟩ := hu
    have he : s*a = (s*x)^(q+1)*b := by
      apply mul_right_cancel₀ (IsUnit.of_mul_eq_one _ hbi).ne_zero
      rw [mul_assoc _ b,mul_comm b,hbi,mul_one,mul_pow,pow_succ s,← ha]
      ring
    rw [he]
    exact unit_mul (unit_pow hx' _) ⟨hb,_,ht,(mul_comm ..).trans hbi⟩
  · apply mem_cancel hu
    have he : s^q*(x^q+x)*(a-x) = -((s*x)^2 * s^(q-2)) := by
      rw [mul_assoc,mul_sub,mul_comm _ a,ha,pow_succ,add_mul,mul_pow]
      rw [show s^q = s^2*s^(q-2) by rw [← pow_add, Nat.add_sub_of_le hq]]
      ring
    rw [he]
    exact U.neg_mem (U.mul_mem (U.pow_mem hx 2) (U.pow_mem hs _))

theorem simple_pole (hq : 2 ≤ q) (U : Subalgebra K A) (x s b a : A)
    (hs : s ∈ U) (hr : s*x ∈ U) (ht : s*x^(q-1) ∈ U)
    (hu : orderUnit U (s*(x^q+x))) (hb : x*b = 1) (ha : a*(x^q+x) = x^(q+1)) :
    b ∈ U ∧ orderUnit U (b*a) := by
  have hmem : b ∈ U := by
    apply mem_cancel hu
    have he : s*(x^q+x)*b = s*x^(q-1)+s := by
      rw [trace_factor hq,mul_assoc,mul_comm x _,mul_assoc,hb,mul_one,mul_add,mul_one]
    rw [he]
    exact U.add_mem ht hs
  refine ⟨hmem,?_,b^(q-1)+1,U.add_mem (U.pow_mem hmem _) U.one_mem,?_⟩
  · apply mem_cancel hu
    have he : s*(x^q+x)*(b*a) = s*(x^q+x)-s*x := by
      rw [mul_comm b a,mul_assoc,← mul_assoc (x^q+x),mul_comm _ a,ha,pow_succ,
        mul_assoc,hb,mul_one,mul_add,add_sub_cancel_right]
    rw [he]
    exact U.sub_mem hu.1 hr
  · apply mul_right_cancel₀ (show x^q+x ≠ 0 from by
      obtain ⟨_,y,_,hy⟩ := hu
      intro he
      rw [he,mul_zero,zero_mul] at hy
      exact zero_ne_one hy)
    rw [one_mul]
    have he : x^q*b^(q-1) = x := by
      calc
        _ = (x*x^(q-1))*b^(q-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q)]
        _ = x := by rw [mul_assoc,← mul_pow,hb,one_pow,mul_one]
    calc
      _ = b * (a*(x^q+x)) * (b^(q-1)+1) := by ring
      _ = x^q+x := by
        rw [ha,pow_succ,mul_left_comm b,mul_comm b,hb,mul_one,mul_add,he,mul_one,add_comm]

end DirectedSteiner.Fixed.Split
