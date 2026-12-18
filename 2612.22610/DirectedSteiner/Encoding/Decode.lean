import DirectedSteiner.Encoding.Binary

/-! Lemma A.2. The derivative part of the stored answer removes
odd inner products. The relative shift cancels the other surviving
off-diagonal terms before the final binary linear functional. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


abbrev Answer (D : Type) := F4 × (D → F4)
abbrev Word (M : ℕ) := Fin M → Bit

variable {M : ℕ} {D : Type} [Fintype D]

theorem dot_add (u q v : Address D) : dot u (q+v) = dot u q + dot u v := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

namespace Matching

variable (m : Matching M D) (x : Word M) (j : Fin M) (q : Address D)

def term (i : Fin M) := rotate (dot (m.u i) q) (x i,0)

def store : Answer D :=
  (∑ i, m.term x q i,fun d => ∑ i, parity (m.u i d) • m.term x q i)

def functional (y : Answer D) := y.1 + ∑ d, parity (m.v j d) • y.2 d

theorem factor (i : Fin M) (a : F4) :
    ∑ d, parity (m.v j d) • parity (m.u i d) • a =
      parity (dot (m.u i) (m.v j)) • a := by
  rw [dot,map_sum,sum_smul]
  apply sum_congr rfl
  intro d _
  rw [map_mul,mul_comm,mul_smul]

theorem expand :
    m.functional j (m.store x q) = ∑ i, (1+parity (dot (m.u i) (m.v j))) • m.term x q i := by
  simp only [functional,store,smul_sum]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [factor,add_smul,one_smul]

theorem cancel_all :
    omega4 (m.functional j (m.store x q)) + m.functional j (m.store x (q+m.v j)) =
    rotate (dot (m.u j) q+2) (x j,0) := by
  rw [expand,expand,map_sum,← sum_add_distrib,sum_eq_single_of_mem j (mem_univ _)]
  · rw [m.same,map_zero,add_zero,one_smul,one_smul,term,term,dot_add,m.same,add_zero,scalar]
  · intro i _ hne
    rw [term,term,dot_add]
    exact cancel (m.other i j hne) _ _

def decoder (s : Bool) (y : Answer D) : Bit :=
  let z := m.functional j y
  (rotate (-(dot (m.u j) q + 2)) (if s then z else omega4 z)).1

theorem xor_identity :
    m.decoder j q false (m.store x q) + m.decoder j q true (m.store x (q+m.v j)) = x j := by
  simp only [decoder,Bool.false_eq_true,ite_false,ite_true]
  rw [← Prod.fst_add,← linear,m.cancel_all,inverse]

end Matching
end DirectedSteiner.Encoding
