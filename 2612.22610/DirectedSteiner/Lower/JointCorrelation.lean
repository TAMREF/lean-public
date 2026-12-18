import DirectedSteiner.Lower.TopCoefficient
import DirectedSteiner.Lower.FiberLift
import DirectedSteiner.Lower.MomentPoly

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def signal (w : Key b m) (x y : Cube b) : ZMod p :=
  linearForm (theta w) (Sum.elim x y)

private theorem lifted_moment [NeZero m] {w : Key b m}
    {A : ZMod m → Joint b p} (hA : ∀ r, Fiber w d r (A r))
    (a : ZMod m → ZMod p) (S T : Finset (Fin b)) (k : ℕ) :
    (∑ x, ∑ y, (∑ r, a r * A r x y) * (parity S x : ZMod p) *
      (parity T y : ZMod p) * signal w x y ^ k) =
    ∑ r, a r * (moment (A r) S T * level w r ^ k) := by
  simp only [moment,sum_mul,mul_sum]
  rw [sum_comm (s:=univ (α:=ZMod m)) (t:=univ (α:=Cube b))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=univ (α:=ZMod m)) (t:=univ (α:=Cube b))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun r _ => ?_
  by_cases he : signal (p:=p) w x y = level w r
  · rw [he]
    simp only [mul_assoc]
  · simp [(hA r).1 x y he]

theorem joint_correlation [NeZero m] [Fact p.Prime] (hp : b < p)
    (hm : 2*m < p) (hd : d ≤ b) (w : Key b m)
    (h : ∀ r : ZMod m, ¬ p ∣ (gram d w r).det.natAbs) {D : ℕ} (hD : D < m) :
    ∃ μ : Joint b p,
      (∑ x, ∑ y, μ x y * signal w x y ^ D) = 1 ∧
      ∀ S T : Finset (Fin b), S.card + T.card ≤ d →
      ∀ e : ℕ, e + d < D →
        ∑ x, ∑ y, μ x y * (parity S x : ZMod p) * (parity T y : ZMod p) *
          signal w x y ^ e = 0 := by
  choose A hA using fun r => lift_fiber hp w r (h r)
  obtain ⟨a,htop,hzero⟩ := leading_weights (level_injective w hm) hD
  let μ : Joint b p := fun x y => ∑ r, a r * A r x y
  refine ⟨μ,?_,?_⟩
  · have hmass (r : ZMod m) : moment (A r) ∅ ∅ = 1 := by
      simpa [moment,parity] using (hA r).2.2 ∅ (by simp)
    have he := lifted_moment hA a ∅ ∅ D
    simpa [μ,parity,hmass,htop] using he
  · intro S T hST e he
    have hk : T.card ≤ d := by omega
    obtain ⟨P,hP,heval⟩ := moment_poly hp (NeZero.pos m)
      (by omega : m < p) w hk hd
    have hdeg : (P * X^e).natDegree < D := by
      apply natDegree_mul_le.trans_lt
      rw [natDegree_X_pow]
      omega
    apply (lifted_moment hA a S T e).trans
    apply Eq.trans _ (hzero _ hdeg)
    refine sum_congr rfl fun r _ => ?_
    rw [heval r (A r) (hA r) S T hST rfl,eval_mul,eval_pow,eval_X]

end DirectedSteiner.Fixed.Odd.Construction
