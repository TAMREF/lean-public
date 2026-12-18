import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Section 13 and Appendix D. The geometric input is isolated as the
one-point spaces, their evaluations and the genus and place counts.
The message space and its product code are built below. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

abbrev Vec (K : Type) (n : ℕ) := Fin n → K

def zeros {K : Type} [Zero K] {m : ℕ} (x : Vec K m) :=
  univ.filter (fun j => x j = 0)

/-- Riemann–Roch and the divisor bound for a fixed selection of m split places.
The multiplication law only concerns functions regular at the chosen places. -/
structure Spaces (K : Type) [Field K] (g m : ℕ) where
  F : Type
  add : AddCommGroup F
  modK : Module K F
  pole : ℕ → Submodule K F
  finite : ∀ u, Module.Finite K (pole u)
  rr : ∀ u, u + 1 ≤ Module.finrank K (pole u) + g
  eval : F →ₗ[K] Vec K m
  constants : 1 ∈ (pole 0).map eval
  nested : Monotone pole
  products : ∀ {u v} {x y : Vec K m}, x ∈ (pole u).map eval → y ∈ (pole v).map eval →
    x * y ∈ (pole (u+v)).map eval
  divisor : ∀ {u} {x : F}, x ∈ pole u → x ≠ 0 → (zeros (eval x)).card ≤ u

attribute [instance] Spaces.add Spaces.modK Spaces.finite

/-- Garcia–Stichtenoth tower over the specified square field. This hypothesis
does not refer to message length, product degree or the desired distance. -/
structure Tower (K : Type) [Field K] [Fintype K] (q : ℕ) where
  order : Fintype.card K = q^2
  genus : ℕ → ℕ
  bound : ∀ e, 2 ≤ e → genus e ≤ q^e
  split : ∀ e, 2 ≤ e → ∀ m, m ≤ (q-1)*q^e → Spaces K (genus e) m

/-- The r-th space contains all products of r encoded words, and contains
the earlier spaces. Products are pointwise. -/
structure Code (K : Type) [Field K] (D w m : ℕ) where
  E : Vec K w →ₗ[K] Vec K m
  inj : Function.Injective E
  family : ℕ → Submodule K (Vec K m)
  nested : Monotone family
  constants : 1 ∈ family 0
  single : ∀ x, E x ∈ family 1
  products : ∀ {u v} {x y : Vec K m}, x ∈ family u → y ∈ family v → x*y ∈ family (u+v)
  length : w ≤ m
  positive : 0 < w
  vanish : ∀ {x : Vec K m}, x ∈ family (D+1) → x ≠ 0 → 4*(zeros x).card ≤ m

variable {K : Type} [Field K] {D w m g q : ℕ}

def Spaces.code (S : Spaces K g m) (hw : 0 < w) (hd : 4*((D+1)*(w+g)) ≤ m) :
    Code K D w m := by
  have hl : w + g < m := by
    have := Nat.le_mul_of_pos_left (w+g) (show 0 < D+1 by omega)
    omega
  have hr : Module.finrank K (Vec K w) ≤ Module.finrank K (S.pole (w+g)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    have := S.rr (w+g)
    omega
  let f := (finrank_le_iff_exists_linearMap.mp hr).choose
  have hf : Function.Injective f := (finrank_le_iff_exists_linearMap.mp hr).choose_spec
  let A := S.eval.comp ((S.pole (w+g)).subtype.comp f)
  have hs {x : S.F} (hx : x ∈ S.pole (w+g)) (hz : S.eval x = 0) : x = 0 := by
    by_contra hn
    have h := S.divisor hx hn
    rw [hz] at h
    simp [zeros] at h
    omega
  refine ⟨A,?_,fun r => (S.pole (r*(w+g))).map S.eval,?_,?_,?_,?_,by omega,hw,?_⟩
  · intro x y h
    apply hf
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact hs ((S.pole (w+g)).sub_mem (f x).property (f y).property)
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
  · intro r t h
    exact Submodule.map_mono (S.nested (Nat.mul_le_mul_right _ h))
  · simpa only [zero_mul] using S.constants
  · intro x
    rw [one_mul]
    exact ⟨f x,(f x).property,rfl⟩
  · intro u v x y hx hy
    rw [add_mul]
    exact S.products hx hy
  · rintro _ ⟨x,hx,rfl⟩ h
    exact (Nat.mul_le_mul_left 4 (S.divisor hx (fun h0 => h (by rw [h0,map_zero])))).trans hd

variable [Fintype K] (T : Tower K q)

include T in
theorem ag (hq : 16*(D+1) ≤ q) (hw : 0 < w) :
    ∃ m, w ≤ m ∧ m ≤ q^3*w ∧ Nonempty (Code K D w m) := by
  let e := max 2 (Nat.clog q w)
  let n := q^e
  have he : 2 ≤ e := le_max_left _ _
  have hq' : 1 < q := by omega
  have hn : w ≤ n := (Nat.le_pow_clog hq' w).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hu : n ≤ q^2*w := by
    by_cases hl : Nat.clog q w ≤ 2
    · rw [show n = q^2 by unfold n e; rw [max_eq_left hl]]
      exact Nat.le_mul_of_pos_right _ hw
    · have hm : q^(Nat.clog q w-1) < w :=
        (Nat.lt_clog_iff_pow_lt hq').mp (by omega)
      rw [show n = q^(Nat.clog q w-1)*q by
        unfold n e
        rw [max_eq_right (by omega),← pow_succ,Nat.sub_add_cancel (by omega)]]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.le_self_pow (by decide) q) hm.le
  have hlength : w ≤ (q-1)*n := hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨(q-1)*n,hlength,?_,⟨(T.split e he _ le_rfl).code hw ?_⟩⟩
  · rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul (Nat.sub_le ..) hu
  · have hg : T.genus e ≤ n := T.bound e he
    calc
      _ ≤ 4*((D+1)*(2*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (8*(D+1))*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/- Appendix D. When the characteristic is large we can discard places.
The coefficient 68 is independent of the field order. -/
include T in
theorem shortened (hq : 8*(D+1) ≤ q-1) (hw : 0 < w)
    (hl : (q-1)*q^2 < 8*(D+1)*w) :
    ∃ m, w ≤ m ∧ m ≤ 68*(D+1)^2*w ∧ Nonempty (Code K D w m) := by
  have hq' : 1 < q := by omega
  let need := 8*(D+1)*w
  have hex : ∃ e, 2 ≤ e ∧ need ≤ (q-1)*q^e := by
    refine ⟨max 2 (Nat.clog q need),le_max_left ..,?_⟩
    exact (Nat.le_pow_clog hq' _).trans
      ((Nat.pow_le_pow_right (by omega) (le_max_right _ _)).trans
        (Nat.le_mul_of_pos_left _ (by omega)))
  let e := Nat.find hex
  obtain ⟨he,hp⟩ : 2 ≤ e ∧ need ≤ (q-1)*q^e := Nat.find_spec hex
  have he' : 2 < e := lt_of_le_of_ne he (fun hh => hl.not_ge (hh.symm ▸ hp))
  have hmin : (q-1)*q^(e-1) < need := lt_of_not_ge fun h =>
    Nat.find_min hex (show e-1 < e by omega) ⟨by omega,h⟩
  have hs : q^e ≤ 2*need := by
    calc
      q^e = q*q^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ 2*(q-1)*q^(e-1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hmin.le
  let g := T.genus e
  have hg : g ≤ q^e := T.bound e he
  have hg' := (Nat.mul_le_mul hq hg)
  let m := 4*((D+1)*(w+g))
  have hm : m ≤ (q-1)*q^e := by
    change 8*(D+1)*w ≤ (q-1)*q^e at hp
    unfold m
    rw [mul_add,mul_add]
    rw [mul_assoc] at hg' hp
    omega
  refine ⟨m,?_,?_,⟨(T.split e he m hm).code hw le_rfl⟩⟩
  · have := Nat.le_mul_of_pos_left (w+g) (show 0 < D+1 by omega)
    unfold m
    omega
  · have h : w+g ≤ 17*(D+1)*w := by
      have := Nat.le_mul_of_pos_left w (show 0 < D+1 by omega)
      unfold need at hs
      rw [mul_assoc] at hs ⊢
      omega
    exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (D+1) h)).trans_eq (by ring)

end DirectedSteiner.Fixed
