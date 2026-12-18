import DirectedSteiner.Fixed.Leading
import DirectedSteiner.Fixed.PathEvaluation

/-! The pole filtration and its dimension bound at a rational point. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical WithZero
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def ball (B : Subalgebra K A) (v : Valuation A ℤᵐ⁰)
    (h : ∀ c, v (algebraMap K A c) ≤ 1) (u : ℕ) : Submodule K A where
  carrier := {x | x ∈ B ∧ v x ≤ WithZero.exp (u : ℤ)}
  zero_mem' := ⟨B.zero_mem, (map_zero v).trans_le zero_le⟩
  add_mem' {x y} hx hy := ⟨B.add_mem hx.1 hy.1, (v.map_add x y).trans (max_le hx.2 hy.2)⟩
  smul_mem' c x hx := by
    refine ⟨B.smul_mem hx.1 c,?_⟩
    rw [Algebra.smul_def,map_mul]
    exact (mul_le_mul_left (h c) (v x)).trans ((one_mul _).trans_le hx.2)

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
variable {q d m : ℕ}

private theorem pole_generators (B : Subalgebra K A) (v : Valuation A ℤᵐ⁰)
    (hr : RationalInfinity K v) (hn : ∀ x ∈ B, x ≠ 0 → 1 ≤ v x) (n : ℕ) :
    ∃ S : Finset A, S.card ≤ n ∧ ∀ x ∈ B, v x < WithZero.exp (n : ℤ) →
      x ∈ Submodule.span K (S : Set A) := by
  induction n with
  | zero =>
    refine ⟨∅, le_rfl, fun x hx h => ?_⟩
    rw [Nat.cast_zero,WithZero.exp_zero] at h
    rw [show x = 0 from Classical.byContradiction fun h' => h.not_ge (hn x hx h')]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨S,hs,hspan⟩ := ih
    have hlow (x : A) (hx : v x < WithZero.exp ((n+1:ℕ):ℤ)) :
        v x ≤ WithZero.exp (n:ℤ) := by
      by_cases h : v x = 0
      · rw [h]; exact zero_le
      rw [← WithZero.exp_log h,WithZero.exp_lt_exp] at hx
      rw [← WithZero.exp_log h,WithZero.exp_le_exp]
      omega
    by_cases h : ∃ y ∈ B, v y = WithZero.exp (n:ℤ)
    · obtain ⟨y,hy,he⟩ := h
      refine ⟨insert y S, (card_insert_le _ _).trans (Nat.succ_le_succ hs),
        fun x hx h => ?_⟩
      have sub : Submodule.span K (S : Set A) ≤ Submodule.span K (↑(insert y S) : Set A) :=
        Submodule.span_mono (fun _ hm => mem_insert_of_mem hm)
      rcases (hlow x h).lt_or_eq with ht | ht
      · exact sub (hspan x hx ht)
      have hx' : x ≠ 0 := by
        intro hzero
        rw [hzero,map_zero] at ht
        exact WithZero.exp_pos.ne ht
      obtain ⟨c,hc⟩ := hr _ _ hx' (ht.trans he.symm)
      have hm := sub (hspan _ (B.sub_mem hx (B.smul_mem hy c)) (hc.trans_eq ht))
      rw [← sub_add_cancel x (c • y)]
      exact Submodule.add_mem _ hm (Submodule.smul_mem _ c
        (Submodule.subset_span (show y ∈ (↑(insert y S) : Set A) from mem_insert_self ..)))
    · exact ⟨S,hs.trans (Nat.le_succ _),fun x hx he => hspan x hx
        ((hlow x he).lt_of_ne (fun e => h ⟨x,hx,e⟩))⟩

theorem bounded_constants [Fintype K] (v : Valuation A ℤᵐ⁰) (c : K) :
    v (algebraMap K A c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc,map_zero,map_zero]; exact zero_le
  have he := congrArg v (congrArg (algebraMap K A) (FiniteField.pow_card_sub_one_eq_one c hc))
  rw [map_pow,map_one,map_pow,map_one] at he
  by_contra! hn
  exact (one_lt_pow hn (Nat.sub_pos_of_lt (Fintype.one_lt_card : 1 < Fintype.card K)).ne').ne he.symm

theorem mem_ball (B : Subalgebra K A) (v : Valuation A ℤᵐ⁰)
    (h : ∀ c, v (algebraMap K A c) ≤ 1) (u : ℕ) (x : A) :
    x ∈ ball B v h u ↔ x ∈ B ∧ v x ≤ WithZero.exp (u : ℤ) := by
  exact Iff.rfl

theorem ball_dimension (B : Subalgebra K A) (v : Valuation A ℤᵐ⁰)
    (h : ∀ c, v (algebraMap K A c) ≤ 1) (hr : RationalInfinity K v)
    (hn : ∀ x ∈ B, x ≠ 0 → 1 ≤ v x) (u : ℕ) :
    Module.Finite K (ball B v h u) ∧ Module.finrank K (ball B v h u) ≤ u+1 := by
  obtain ⟨S,hs,ht⟩ := pole_generators B v hr hn (u+1)
  have hle : ball B v h u ≤ Submodule.span K (S : Set A) := by
    intro x hx
    apply ht x hx.1
    exact hx.2.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
  exact ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card S).trans hs)⟩

theorem at_paths [IsDomain A] [Fintype K] (C : Chart K A q d) (B : Subalgebra K A)
    (hr : RationalInfinity K C.v) (hn : ∀ x ∈ B, x ≠ 0 → 1 ≤ C.v x)
    (hd : ∃ a ∈ B, (∀ p, C.ev p a ≠ 0) ∧ ∀ i, a * C.x i ∈ B)
    {g : ℕ} (hrr : ∀ u, u+1 ≤ Module.finrank K (ball B C.v (bounded_constants C.v) u) + g)
    (places : Fin m ↪ paths q K d) : Nonempty (Spaces K g m) := by
  let F := ball B C.v (bounded_constants C.v)
  let E : A →ₐ[K] Vec K m := AlgHom.pi (fun j : Fin m => C.ev (places j))
  have hi (i j) : E (C.x i) j = (places j).val i := C.coord (places j) i
  have h1 : (1:A) ∈ F 0 := by
    refine ⟨B.one_mem,?_⟩
    rw [map_one,Nat.cast_zero,WithZero.exp_zero]
  have hm : Monotone F := by
    intro u w huw x hx
    exact ⟨hx.1,hx.2.trans (WithZero.exp_le_exp.mpr (by omega))⟩
  have hm' : ∀ {u w} {x y : A}, x ∈ F u → y ∈ F w → x*y ∈ F (u+w) := by
    intro u w x y hx hy
    refine ⟨B.mul_mem hx.1 hy.1,?_⟩
    rw [map_mul,Nat.cast_add,WithZero.exp_add]
    exact (mul_le_mul_left hx.2 _).trans (mul_le_mul_right hy.2 _)
  have hex (x : A) (hx : x ∈ B) : ∃ u, x ∈ F u := by
    refine ⟨(C.v x).log.toNat,hx,?_⟩
    by_cases h : C.v x = 0
    · rw [h]; exact zero_le
    exact (WithZero.exp_log h).symm.trans_le (WithZero.exp_le_exp.mpr (by omega))
  obtain ⟨a,ha,hev,hp⟩ := hd
  have hs := reaches places C.x E hi F ⟨0,h1⟩ hm hm'
    ⟨a,fun j => hev (places j),hex a ha,fun i => hex _ (hp i)⟩
  have H (u) := ball_dimension B C.v (bounded_constants C.v) hr hn u
  have hf : ∀ u, Module.Finite K (F u) := fun u => (H u).1
  exact spaces_of_filtration F E h1 hm hm' (fun u => (H u).2) hs hrr

end DirectedSteiner.Fixed.Split
