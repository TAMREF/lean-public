import DirectedSteiner.Fixed.Coordinates
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! The all-zero formal branch and all its immediate lifts. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical

abbrev SeriesField (K : Type) [Field K] := FractionRing (PowerSeries K)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {q : ℕ}

def regularAt (φ : A →ₐ[K] SeriesField K) : Subalgebra K A :=
  (IsScalarTower.toAlgHom K (PowerSeries K) (SeriesField K)).range.comap φ

def hasValue (φ : A →ₐ[K] SeriesField K) (x : A) (c : K) : Prop :=
  ∃ f : PowerSeries K, algebraMap (PowerSeries K) (SeriesField K) f = φ x ∧
    PowerSeries.constantCoeff f = c

def seriesX (K : Type) [Field K] : SeriesField K :=
  algebraMap (PowerSeries K) (SeriesField K) PowerSeries.X

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

private theorem unit_factor {f : PowerSeries K}
    (hf : PowerSeries.constantCoeff f = 0) (hq : 2 ≤ q) :
    IsUnit (f^(q-1)+1) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [map_add,map_pow,hf,zero_pow (by omega : q-1 ≠ 0),zero_add,map_one]
  exact isUnit_one

private theorem clear_series (u : PowerSeries K) (x : SeriesField K) :
    ∃ n : ℕ, ∃ y : PowerSeries K, algebraMap (PowerSeries K) (SeriesField K) y =
      (algebraMap (PowerSeries K) (SeriesField K) (PowerSeries.X*u))^n * x := by
  let F := algebraMap (PowerSeries K) (SeriesField K)
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries K)) x
  let g : PowerSeries K := b.val
  have hg : g ≠ 0 := nonZeroDivisors.ne_zero b.property
  change x * F g = F a at he
  obtain ⟨c,hc⟩ := (PowerSeries.isUnit_divided_by_X_pow_order hg).exists_right_inv
  let n := g.order.toNat
  have heq : g * c = PowerSeries.X ^ n := by
    calc
      _ = (PowerSeries.X ^ n * g.divXPowOrder) * c := by
        rw [show PowerSeries.X ^ n * g.divXPowOrder = g from PowerSeries.X_pow_order_mul_divXPowOrder]
      _ = _ := by rw [mul_assoc,hc,mul_one]
  refine ⟨n,a*c*u^n,?_⟩
  change F (a*c*u^n) = F (PowerSeries.X*u)^n * x
  rw [map_mul,map_mul,← he,mul_assoc x,← map_mul,heq,map_pow,map_pow,map_mul,mul_pow]
  ac_rfl

private theorem lift_series (f : PowerSeries K) (hf : PowerSeries.constantCoeff f = 0)
    (hq : 2 ≤ q) :
    ∃ g : PowerSeries K, g^q+g = f ∧ PowerSeries.constantCoeff g = 0 := by
  let I := Ideal.span ({PowerSeries.X} : Set (PowerSeries K))
  have h₀ : Polynomial.eval 0 (relation q f) ∈ I := by
    rw [relation,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,zero_pow (by omega : q ≠ 0),add_zero]
    exact Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr (by simp [hf]))
  have h₁ : IsUnit (Ideal.Quotient.mk I (Polynomial.eval 0 (Polynomial.derivative (relation q f)))) := by
    rw [relation,map_sub,map_add,Polynomial.derivative_C,Polynomial.derivative_X_pow,
      Polynomial.derivative_X,sub_zero,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,zero_pow (by omega : q-1 ≠ 0),mul_zero,zero_add,
      Polynomial.eval_one,map_one]
    exact isUnit_one
  obtain ⟨g,hg,hm⟩ := HenselianRing.exists_isRoot h₀ h₁
  rw [sub_zero] at hm
  refine ⟨g,?_,PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hm)⟩
  change Polynomial.eval g (relation q f) = 0 at hg
  rwa [relation,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] at hg

theorem value_regular {φ : A →ₐ[K] SeriesField K} {x : A} {c : K} (hx : hasValue φ x c) :
    x ∈ regularAt φ ∧ (∀ y : A, x*y = 1 → c ≠ 0 → y ∈ regularAt φ) := by
  obtain ⟨f,hf,hc⟩ := hx
  refine ⟨⟨f,hf⟩,?_⟩
  intro y hy hn
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (hc.trans_ne hn))
  obtain ⟨g,hg⟩ := hu.exists_right_inv
  refine ⟨g,?_⟩
  change algebraMap (PowerSeries K) (SeriesField K) g = φ y
  apply left_inv_eq_right_inv (a:=φ x)
  · rw [← hf,← map_mul,mul_comm,hg,map_one]
  · rw [← map_mul,hy,map_one]

theorem zero_parameter (φ : A →ₐ[K] SeriesField K) (x a : A) (hq : 2 ≤ q)
    (hx : hasValue φ x 0) (hu : IsUnit x) (ha : a * (x^q+x) = x^(q+1)) :
    hasValue φ a 0 := by
  obtain ⟨f,hf,h₀⟩ := hx
  obtain ⟨g,hg⟩ := (unit_factor h₀ hq).exists_right_inv
  have he : a*(x^(q-1)+1) = x^q := by
    apply hu.mul_right_cancel
    rw [mul_assoc,add_mul,one_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q),ha,pow_succ]
  refine ⟨f^q*g,?_,?_⟩
  · rw [map_mul,map_pow,hf,← map_pow,← he,map_mul,mul_assoc]
    rw [map_add,map_pow,map_one,← hf,← map_pow,← map_one (algebraMap (PowerSeries K) (SeriesField K)),
      ← map_add,← map_mul,hg,map_one,mul_one]
  · rw [map_mul,map_pow,h₀,zero_pow (by omega : q ≠ 0),zero_mul]

theorem zero_residue (φ : A →ₐ[K] SeriesField K) (t : A) (hu : IsUnit t)
    (hq : 2 ≤ q) (ht : φ t = (seriesX K)^q + seriesX K) :
    t ∈ regularAt φ ∧ (∀ x ∈ regularAt φ, ∃ c : K, ∃ y ∈ regularAt φ,
      x = algebraMap K A c + t*y) ∧ ∀ x, ∃ n : ℕ, t^n * x ∈ regularAt φ := by
  let F := algebraMap (PowerSeries K) (SeriesField K)
  let u : PowerSeries K := PowerSeries.X^(q-1)+1
  have htu : F (PowerSeries.X*u) = φ t := by
    rw [ht,seriesX]
    unfold u F
    rw [mul_add,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q),mul_one,map_add,map_pow]
  refine ⟨⟨PowerSeries.X*u,htu⟩,?_,?_⟩
  · rintro x ⟨f,hf⟩
    change F f = φ x at hf
    let c := PowerSeries.constantCoeff f
    have hc : F (PowerSeries.C c) = φ (algebraMap K A c) := by
      rw [φ.commutes,PowerSeries.C_eq_algebraMap,← IsScalarTower.algebraMap_apply]
    obtain ⟨g,hg⟩ : PowerSeries.X ∣ f - PowerSeries.C c :=
      PowerSeries.X_dvd_iff.mpr (by rw [map_sub,PowerSeries.constantCoeff_C]; exact sub_self _)
    obtain ⟨v,hv⟩ := (unit_factor (K:=K) PowerSeries.constantCoeff_X hq).exists_right_inv
    obtain ⟨b,hb⟩ := hu.exists_right_inv
    let y := b * (x - algebraMap K A c)
    have hy : t*y = x - algebraMap K A c := by unfold y; rw [← mul_assoc,hb,one_mul]
    refine ⟨c,y,⟨v*g,?_⟩,by rw [hy,add_sub_cancel]⟩
    change F (v*g) = φ y
    apply (hu.map φ).mul_left_cancel
    rw [← map_mul,hy,map_sub,← hf,← hc,← map_sub,hg,← htu,← map_mul]
    change u * v = 1 at hv
    rw [mul_assoc,← mul_assoc u v,hv,one_mul]
  · intro x
    obtain ⟨n,g,hg⟩ := clear_series u (φ x)
    refine ⟨n,g,?_⟩
    change F g = φ (t^n * x)
    rw [map_mul,map_pow,← htu]
    exact hg

theorem zero_lifts {p e : ℕ} [CharP K p] [Fact p.Prime] (hq : 2 ≤ q) (hpow : q = p^e)
    (φ : A →ₐ[K] SeriesField K) (a : A) (ha : hasValue φ a 0) :
    let B := AdjoinRoot (relation q a)
    ∃ (ψ : K → B →ₐ[K] SeriesField K) (z : SeriesField K),
      ∀ c : K, c^q+c = 0 →
        (∀ x, ψ c (algebraMap A B x) = φ x) ∧
        ψ c (AdjoinRoot.root (relation q a)) = z + algebraMap K (SeriesField K) c ∧
        hasValue (ψ c) (AdjoinRoot.root (relation q a)) c := by
  intro B
  obtain ⟨f,hf,h₀⟩ := ha
  obtain ⟨g,hg,hg₀⟩ := lift_series f h₀ hq
  let F := algebraMap (PowerSeries K) (SeriesField K)
  let z := F g
  have hz : z^q + z = φ a := by
    unfold z
    rw [← map_pow,← map_add,hg]
    exact hf
  let b (c : K) := if c^q + c = 0 then c else 0
  have hb (c : K) : b c^q + b c = 0 := by
    unfold b
    split
    · assumption
    · rw [zero_pow (by omega : q ≠ 0),zero_add]
  let _ : CharP (SeriesField K) p :=
    charP_of_injective_algebraMap (algebraMap K (SeriesField K)).injective p
  let r (c : K) := z + algebraMap K (SeriesField K) (b c)
  have hr (c : K) : Polynomial.eval₂ φ.toRingHom (r c) (relation q a) = 0 := by
    rw [relation,Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C,sub_eq_zero]
    have hp (X Y : SeriesField K) : (X+Y)^q = X^q+Y^q := by
      rw [hpow,add_pow_char_pow]
    unfold r
    rw [hp,add_add_add_comm,hz,← map_pow,← map_add,hb,map_zero,add_zero]
    rfl
  refine ⟨fun c => AdjoinRoot.liftAlgHom (relation q a) φ (r c) (hr c),z,?_⟩
  intro c hc
  have hr' : r c = z + algebraMap K (SeriesField K) c := by simp only [r,b,ite_eq_left hc]
  refine ⟨fun x => AdjoinRoot.liftAlgHom_of _ _ _ (hr c) x,
    (AdjoinRoot.liftAlgHom_root _ _ _ (hr c)).trans hr',g+PowerSeries.C c,?_,?_⟩
  · refine Eq.trans ?_ ((AdjoinRoot.liftAlgHom_root _ _ _ (hr c)).trans hr').symm
    rw [map_add,PowerSeries.C_eq_algebraMap,← IsScalarTower.algebraMap_apply]
  · rw [map_add,hg₀,PowerSeries.constantCoeff_C,zero_add]

end DirectedSteiner.Fixed.Split
