import DirectedSteiner.Fixed.LocalBasis

/-! Residue dimension bounds for finite local orders. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] {q n : ℕ}

def residues (U : Subalgebra K A) (t : A) (n : ℕ) : Prop :=
  ∃ v : Fin n → A, ∀ x ∈ U, ∃ c : Fin n → K, ∃ y ∈ U, x = (∑ i, c i • v i) + t*y

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

omit [IsScalarTower K A B] in
private theorem unit_term {U : Subalgebra K A} {s : A} {W : Subalgebra K B} {r : B}
    (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z) (i : ℕ) (hi : i < q)
    {c : A} (hc : c ∈ U) : algebraMap A B (twist s i * c) * r^i ∈ W := by
  let j : Fin q := ⟨i,hi⟩
  apply (hw _).mpr
  refine ⟨fun k => if k = j then c else 0,fun k => by dsimp only; split; exact hc; exact U.zero_mem,?_⟩
  rw [Fintype.sum_eq_single j]
  · simp [j]
  · intro k hk; simp [hk]

omit [IsScalarTower K A B] in
private theorem residue_term (hq : 2 ≤ q) {U : Subalgebra K A} {s : A}
    {W : Subalgebra K B} {r : B}
    (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z)
    (hr : ∃ a ∈ U, algebraMap A B s * (r^q+r) = algebraMap A B a)
    (i : Fin q) {c : A} (hc : c ∈ U) :
    r * (algebraMap A B (s*c) * r^i.val) ∈ W := by
  have hn {j : ℕ} (hj : j ≠ 0) (hj' : j < q) {d : A} (hd : d ∈ U) :
      algebraMap A B (s*d) * r^j ∈ W := by
    simpa only [twist,ite_eq_right hj] using unit_term hw j hj' hd
  rw [mul_left_comm,← pow_succ']
  by_cases hl : i.val + 1 < q
  · exact hn (by omega) hl hc
  obtain ⟨a,ha,he⟩ := hr
  have heq : algebraMap A B (s*c) * r^(i.val+1) =
      algebraMap A B (a*c) - algebraMap A B (s*c) * r := by
    rw [show i.val+1 = q by omega,map_mul,map_mul,← he]
    ring
  rw [heq]
  apply W.sub_mem
  · simpa only [twist,ite_true,one_mul,pow_zero,mul_one] using
      unit_term hw 0 (by omega) (U.mul_mem ha hc)
  · simpa only [pow_one] using hn (by decide : 1 ≠ 0) hq hc

theorem residues_unit (U : Subalgebra K A) : residues U 1 0 := by
  exact ⟨fun _ => 0,fun x hx => ⟨fun _ => 0,x,hx,by simp⟩⟩

theorem residues_lift {U : Subalgebra K A} {s t : A} {W : Subalgebra K B} {r : B}
    (ht : residues U t n) (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z) :
    residues W (algebraMap A B t) (q*n) := by
  obtain ⟨v,hv⟩ := ht
  let e : Fin (q*n) ≃ Fin q × Fin n := finProdFinEquiv.symm
  let V (p : Fin q × Fin n) := algebraMap A B (twist s p.1.val * v p.2) * r^p.1.val
  refine ⟨fun k => V (e k),?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (hw x).mp hx
  choose c y hy heq using fun i => hv (u i) (hu i)
  refine ⟨fun k => c (e k).1 (e k).2,
    ∑ i, algebraMap A B (twist s i.val * y i) * r^i.val,
    (hw _).mpr ⟨y,hy,rfl⟩,?_⟩
  rw [e.sum_comp (fun p => c p.1 p.2 • V p),Fintype.sum_prod_type,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [heq i,mul_add,map_add,add_mul]
  congr 1
  · rw [Finset.mul_sum,map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [V,Algebra.smul_def,IsScalarTower.algebraMap_apply K A B,map_mul]
    ring
  · simp only [map_mul]
    ring

theorem residues_ramified (hq : 2 ≤ q) {U : Subalgebra K A} {s : A}
    {W : Subalgebra K B} {r b : B} (hb : r*b = 1) (hs : s ∈ U)
    (ht : residues U s n) (hw : ∀ z, z ∈ W ↔ integralBlock q U s r z)
    (hr : ∃ a ∈ U, algebraMap A B s * (r^q+r) = algebraMap A B a) :
    residues W b n := by
  obtain ⟨v,hv⟩ := ht
  refine ⟨fun i => algebraMap A B (v i),?_⟩
  intro x hx
  obtain ⟨u,hu,hx⟩ := (hw x).mp hx
  let i : Fin q := ⟨0,by omega⟩
  obtain ⟨c,y,hy,heq⟩ := hv (u i) (hu i)
  let z := x - ∑ j, c j • algebraMap A B (v j)
  have hz : z = algebraMap A B (s*y) * r^i.val +
      ∑ j ∈ univ.erase i, algebraMap A B (s*u j) * r^j.val := by
    unfold z
    rw [hx,← add_sum_erase _ _ (mem_univ i),heq,add_sub_right_comm]
    congr 1
    · simp only [i,twist,ite_true,one_mul,pow_zero,mul_one,map_add,map_sum,
        Algebra.smul_def,IsScalarTower.algebraMap_apply K A B,map_mul]
      ring
    · apply sum_congr rfl
      intro j hj
      have hj' : j.val ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      simp only [twist,ite_eq_right hj']
  have hstable : z ∈ W ∧ r*z ∈ W := by
    rw [hz,mul_add,Finset.mul_sum]
    constructor
    · apply W.add_mem
      · simpa only [i,twist,ite_true,one_mul] using unit_term hw 0 (by omega) (U.mul_mem hs hy)
      · apply W.sum_mem
        intro j hj
        have hj' : j.val ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
        simpa only [twist,ite_eq_right hj'] using unit_term hw _ j.isLt (hu j)
    · exact W.add_mem (residue_term hq hw hr i hy)
        (W.sum_mem (fun j _ => residue_term hq hw hr j (hu j)))
  refine ⟨c,r*z,hstable.2,?_⟩
  rw [← mul_assoc,mul_comm b,hb,one_mul]
  exact (add_sub_cancel ..).symm

end DirectedSteiner.Fixed.Split
