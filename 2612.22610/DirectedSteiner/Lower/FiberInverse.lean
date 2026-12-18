import DirectedSteiner.Lower.FiberWeights

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable [Fact p.Prime]

private theorem unit_cast {z : ℤ} (h : ¬ p ∣ z.natAbs) : IsUnit (z : ZMod p) := by
  have hu : IsUnit (z.natAbs : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr h).symm
  rw [← Int.cast_natCast,Int.natCast_natAbs] at hu
  rcases le_total 0 z with hz|hz
  · rwa [abs_of_nonneg hz] at hu
  · rw [abs_of_nonpos hz,Int.cast_neg] at hu
    simpa only [neg_neg] using hu.neg

theorem balanced_weights (w : Key b m) (r : ZMod m)
    (h : ¬ p ∣ (gram d w r).det.natAbs) :
    ∃ σ : Cube b → ZMod p, balanced w r d σ := by
  let M := (gram d w r).map (fun z => (z : ZMod p))
  have hm : IsUnit M.det := by
    unfold M
    rw [← Int.cast_det]
    exact unit_cast h
  let v := (M⁻¹).mulVec (fun _ => (1 : ZMod p))
  have hv : M.mulVec v = fun _ => (1 : ZMod p) := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hm,Matrix.one_mulVec]
  let σ (x : Cube b) := ∑ j : Low b d,
    if hash w x = r then (parity j.val x : ZMod p) * v j else 0
  refine ⟨σ,fun x hx => by simp [σ,hx],?_⟩
  intro S hS
  have he : (∑ j, M ⟨S,hS⟩ j * v j) = 1 := congrFun hv ⟨S,hS⟩
  apply Eq.trans _ he
  simp only [M,Matrix.map_apply,gram,Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_zero,σ,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  by_cases hx : hash w x = r
  · simp only [hx,ite_true]
    ring
  · simp [hx]

end DirectedSteiner.Fixed.Odd.Construction
