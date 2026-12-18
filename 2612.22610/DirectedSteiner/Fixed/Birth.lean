import DirectedSteiner.Fixed.Branches
import DirectedSteiner.Fixed.ZeroPath

/-! Each nonzero lift off the all-zero path starts one finite branch. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical

variable {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {d q : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

omit [IsDomain A] in
private theorem unit_at_value {φ : A →ₐ[K] SeriesField K} {x : A} {c : K}
    (hx : hasValue φ x c) (hc : c ≠ 0) (hu : IsUnit x) : orderUnit (regularAt φ) x := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  exact ⟨(value_regular hx).1,b,(value_regular hx).2 b hb hc,hb⟩

omit [IsDomain A] in
private theorem small_at_zero {φ : A →ₐ[K] SeriesField K} {x : A} (hq : 2 ≤ q)
    (hx : hasValue φ x 0) (hu : IsUnit (x^q+x)) : smallAt q (regularAt φ) x := by
  refine ⟨(value_regular hx).1,unit_at_value (c := 1) ?_ one_ne_zero ?_⟩
  · obtain ⟨f,hf,hz⟩ := hx
    exact ⟨f^(q-1)+1,by rw [map_add,map_add,map_one,map_one,map_pow,map_pow,hf],
      by rw [map_add,map_pow,hz,zero_pow (by omega : q-1 ≠ 0),zero_add,map_one]⟩
  · apply isUnit_of_dvd_unit _ hu
    exact ⟨x,by rw [add_mul,one_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q)]⟩

theorem branch_birth (hq : 2 ≤ q) (hpow : ∀ x y : A, (x+y)^q = x^q+y^q)
    (C : Chart K A q d) (a : A) (ha : parameterAt C a) (φ : A →ₐ[K] SeriesField K)
    (ht : φ (traceBase C) = (seriesX K)^q + seriesX K) (c : K) (hc : c ≠ 0)
    (htr : c^q+c = 0) (hfix : (c^(q+1))^q = c^(q+1))
    (hx : hasValue φ (C.x (Fin.last d)) c)
    (hz : ∀ i : Fin d, hasValue φ (C.x i.castSucc) 0) :
    Branch C a d (regularAt φ) := by
  obtain ⟨htm,hres,hclear⟩ := zero_residue φ (traceBase C) (C.traceUnit 0) hq ht
  have hr : residues (regularAt φ) (traceBase C) 1 := by
    refine ⟨fun _ => 1,fun x h => ?_⟩
    obtain ⟨t,y,hy,he⟩ := hres x h
    exact ⟨fun _ => t,y,hy,by simpa [Algebra.smul_def] using he⟩
  have hu := unit_at_value hx hc (coord_unit C hq _)
  refine ⟨htm,hclear,by simpa using hr,?_,?_⟩
  · intro h
    have hd : d = 0 := by omega
    have hlast : Fin.last d = 0 := Fin.ext (by simpa using hd)
    have heq : traceBase C * a = (C.x (Fin.last d))^(q+1) := by
      rw [mul_comm]
      unfold traceBase
      rw [← hlast]
      exact ha
    refine ⟨traceBase C,htm,C.traceUnit 0,by rw [show q^d = 1 by rw [hd,pow_zero]]; exact hr,?_⟩
    rw [heq]
    obtain ⟨hm,y,hy,he⟩ := hu
    exact ⟨(regularAt φ).pow_mem hm _,y^(q+1),(regularAt φ).pow_mem hy _,
      by rw [← mul_pow,he,one_pow]⟩
  · intro h
    let i : Fin d := ⟨d-1,by omega⟩
    have hilast : i.succ = Fin.last d := Fin.ext (by simp [i]; omega)
    have hsmall (j : Fin d) : smallAt q (regularAt φ) (C.x j.castSucc) :=
      small_at_zero hq (hz j) (C.traceUnit _)
    let x := C.x (Fin.last d)
    let α := algebraMap K A c
    have hα : α^q+α = 0 := by rw [← map_pow,← map_add,htr,map_zero]
    have hβ : (α^(q+1))^q = α^(q+1) := by rw [← map_pow,← map_pow,hfix]
    have hshift : hasValue φ (x-α) 0 := by
      obtain ⟨f,hf,hfc⟩ := hx
      refine ⟨f - PowerSeries.C c,?_,by rw [map_sub,hfc,PowerSeries.constantCoeff_C,sub_self]⟩
      rw [map_sub,map_sub,hf,φ.commutes,PowerSeries.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply]
    have htu : IsUnit ((x-α)^q+(x-α)) := by
      have he := hpow (x-α) α
      rw [sub_add_cancel] at he
      have htx : (x-α)^q+(x-α) = x^q+x := by
        rw [he]
        linear_combination -hα
      rw [htx]
      exact C.traceUnit _
    have hstep := C.step i
    rw [hilast] at hstep
    obtain ⟨b,hb⟩ := (coord_unit C hq i.castSucc).exists_right_inv
    refine ⟨i.castSucc,by simp [i]; omega,?_,α^(q+1),
      (regularAt φ).pow_mem ((regularAt φ).algebraMap_mem c) _,hβ,b,hb,
      first_offset hq hpow (regularAt φ) x (C.x i.castSucc) b a α hu
        (small_at_zero hq hshift htu) (hsmall i) hα hβ hb hstep ha⟩
    intro j hj
    exact hsmall ⟨j.val,hj.trans_lt i.isLt⟩

end DirectedSteiner.Fixed.Split
