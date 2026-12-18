import DirectedSteiner.Fixed.Fibres
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! The Hermitian one-point filtration, indexed by reduced monomials. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Hermitian

abbrev Key (q : ℕ) := ℕ × Fin q
abbrev Form (K : Type) [Field K] (q : ℕ) := Key q →₀ K

variable {K : Type} [Field K] {q : ℕ}

def wt (i : Key q) := q*i.1+(q+1)*i.2.val
def ev (i : Key q) (z : Point K q) := z.val.1^i.1 * z.val.2^i.2.val
def evaluate (K : Type) [Field K] (q : ℕ) : Form K q →ₗ[K] (Point K q → K) :=
  Finsupp.linearCombination K ev
def pole (K : Type) [Field K] (q u : ℕ) : Submodule K (Form K q) :=
  Finsupp.supported K K {i | wt i ≤ u}

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private theorem keys_finite (hw : Function.Injective (@wt q)) (u : ℕ) :
    Finite {i : Key q | wt i ≤ u} := by
  let f (i : {i : Key q | wt i ≤ u}) : Fin (u+1) := ⟨wt i.val,Nat.lt_succ_of_le i.property⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (hw (congrArg Fin.val h)))

private theorem monomial_mem {u : ℕ} (i : Key q) (hi : wt i ≤ u) :
    ev i ∈ (pole K q u).map (evaluate K q) := by
  refine ⟨Finsupp.single i 1, Finsupp.single_mem_supported K 1 hi, ?_⟩
  rw [evaluate, Finsupp.linearCombination_single, one_smul]

private theorem monomial_mul (hq : 2 ≤ q) {u v : ℕ} (i j : Key q)
    (hi : wt i ≤ u) (hj : wt j ≤ v) :
    ev i * ev j ∈ (pole K q (u+v)).map (evaluate K q) := by
  have hw : q*(i.1+j.1) + (q+1)*(i.2.val+j.2.val) ≤ u+v := by
    apply le_trans _ (Nat.add_le_add hi hj)
    unfold wt
    exact le_of_eq (by ring)
  by_cases hs : i.2.val + j.2.val < q
  · let k : Key q := (i.1+j.1,⟨i.2.val+j.2.val,hs⟩)
    have he : ev (K:=K) i * ev j = ev k := by
      funext z
      simp only [Pi.mul_apply,ev,k,pow_add]
      ring
    rw [he]
    exact monomial_mem k hw
  · let t := i.2.val + j.2.val - q
    have he : t+q = i.2.val+j.2.val := by unfold t; omega
    have ht : t+1 < q := by omega
    let k : Key q := (i.1+j.1+(q+1),⟨t,by omega⟩)
    let l : Key q := (i.1+j.1,⟨t+1,ht⟩)
    rw [← he] at hw
    have hk : wt k ≤ u+v := by
      apply le_trans _ hw
      simp only [k,wt]
      exact le_of_eq (by ring)
    have hl : wt l ≤ u+v := by
      apply le_trans _ hw
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : t+1 ≤ t+q)) _
    have hprod : ev (K:=K) i * ev j = ev k - ev l := by
      funext z
      have hz : z.val.2^q = z.val.1^(q+1) - z.val.2 := eq_sub_of_add_eq z.property
      simp only [Pi.mul_apply,Pi.sub_apply,ev,k,l]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← he, pow_add _ t q, hz,
        pow_add _ (i.1+j.1) (q+1), pow_succ _ t]
      ring
    rw [hprod]
    exact Submodule.sub_mem _ (monomial_mem k hk) (monomial_mem l hl)

theorem weight_inj : Function.Injective (@wt q) := by
  have rem (i : Key q) : wt i % q = i.2.val := by
    rw [show wt i = i.2.val + q * (i.1+i.2.val) by unfold wt; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2.isLt]
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hbd : b = d := Fin.ext ((rem (a,b)).symm.trans
    ((congrArg (· % q) h).trans (rem (c,d))))
  subst d
  change q*a + (q+1)*b.val = q*c + (q+1)*b.val at h
  rw [Nat.mul_left_cancel (Nat.zero_lt_of_lt b.isLt) (Nat.add_right_cancel h)]

theorem finite (K : Type) [Field K] (q u : ℕ) :
    Module.Finite K (pole K q u) := by
  have := keys_finite (@weight_inj q) u
  exact Module.Finite.equiv
    (Finsupp.supportedEquivFinsupp (M:=K) (R:=K) {i : Key q | wt i ≤ u}).symm

theorem dimension (K : Type) [Field K] {q : ℕ} (hq : 2 ≤ q) (u : ℕ) :
    u+1 ≤ Module.finrank K (pole K q u) + q^2 := by
  let T := {i : Key q | wt i ≤ u}
  have := keys_finite (@weight_inj q) u
  let : Fintype T := Fintype.ofFinite T
  have rank : Module.finrank K (pole K q u) = Fintype.card T :=
    (Finsupp.supportedEquivFinsupp (M:=K) (R:=K) T).finrank_eq.trans
      (Module.finrank_finsupp_self K)
  let key (n : ℕ) : Key q := (n/q,⟨n%q,Nat.mod_lt _ (by omega)⟩)
  have hk (n : ℕ) : (key n).2.val + q*(key n).1 = n := Nat.mod_add_div n q
  have hw (n : ℕ) : wt (key n) ≤ n+q^2 := by
    calc
      _ = (key n).2.val + q*(key n).1 + q*(key n).2.val := by unfold wt; ring
      _ ≤ _ := by rw [hk, sq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (key n).2.isLt.le) _
  let f (n : Fin (u+1-q^2)) : T := ⟨key n,(hw n).trans (by omega)⟩
  have hinj : Function.Injective f := by
    intro n m h
    have he : key n = key m := congrArg Subtype.val h
    apply Fin.ext
    exact (hk n).symm.trans (he ▸ hk m)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at h
  rw [rank]
  omega

theorem constants (hq : 2 ≤ q) :
    1 ∈ (pole K q 0).map (evaluate K q) := by
  let i : Key q := (0,⟨0,by omega⟩)
  have h : ev (K:=K) i = 1 := by funext z; simp [ev,i]
  rw [← h]
  exact monomial_mem i (by simp [wt,i])

theorem nested (K : Type) [Field K] (q : ℕ) : Monotone (pole K q) := by
  intro u v huv
  exact Finsupp.supported_mono fun _ h => le_trans h huv

theorem products (hq : 2 ≤ q) {u v : ℕ} {x y : Point K q → K}
    (hx : x ∈ (pole K q u).map (evaluate K q)) (hy : y ∈ (pole K q v).map (evaluate K q)) :
    x*y ∈ (pole K q (u+v)).map (evaluate K q) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  have expand (a : Form K q) : evaluate K q a = ∑ i ∈ a.support, a i • ev i :=
    Finsupp.linearCombination_apply K a
  rw [expand f,expand g,sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [smul_mul_assoc, mul_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j hj
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (monomial_mul hq i j
    ((Finsupp.mem_supported K f).mp hf hi) ((Finsupp.mem_supported K g).mp hg hj))

end DirectedSteiner.Fixed.Hermitian
