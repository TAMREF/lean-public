import DirectedSteiner.Reopt.Prefix

/-! Invert the unqueried maps independently at each stage. For a witness the inverse takes every old prefix to exactly one compatible prefix. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}

namespace Reader
variable (U : Reader P) (v : History V)

def liftAt (i : Fin h) (w : W) : Z :=
  ((U.bij i (v i)).surjOn (Set.mem_univ w)).choose

theorem allowed (i : Fin h) (w : W) : U.liftAt v i w ∈ P.codes i (v i) :=
  ((U.bij i (v i)).surjOn (Set.mem_univ w)).choose_spec.1

@[simp] theorem read_lift (i : Fin h) (w : W) : U.read i (U.liftAt v i w) = w :=
  ((U.bij i (v i)).surjOn (Set.mem_univ w)).choose_spec.2

def decode {n : ℕ} (hn : n ≤ h) (x : Fin n → W) : Fin n → Z :=
  fun j => U.liftAt v (j.castLE hn) (x j)

@[simp] theorem encode_decode {n : ℕ} (hn : n ≤ h) (x : Fin n → W) :
    readPrefix U hn (U.decode v hn x) = x := funext fun _ => U.read_lift ..

theorem inverse {z : Fin h → Z} (hz : P.Compatible v z) :
    U.decode v le_rfl (view U z) = z := by
  funext i
  exact (U.bij i (v i)).injOn (U.allowed _ i (U.read i (z i))) (hz i) (U.read_lift ..)

variable [Fintype C]
def lifted : Given P → Actual P
  | .state ⟨j,x⟩ => .state ⟨j,U.decode v (Nat.le_of_lt_succ j.isLt) x⟩
  | .pay ⟨i,x⟩ => .pay ⟨i,U.decode v i.isLt.le x,v i⟩
  | .port (z,j) => .port (U.decode v le_rfl z,j)

theorem retract (x : Given P) : showAt U (U.lifted v x) = x := by
  rcases x with ⟨i,x⟩|⟨i,x⟩|⟨t,j⟩ <;> simp [lifted,showAt,view]

theorem branch (x : Given P) :
    ∃ a : Route P, dest a = U.lifted v x ∧ source a = (prev P x).map (U.lifted v) := by
  rcases x with ⟨j,x⟩|⟨i,x⟩|p
  · induction j using Fin.cases with
    | zero =>
      refine ⟨.start,?_,rfl⟩
      apply congrArg Stage.state
      exact Sigma.ext rfl (heq_of_eq (funext fun j => Fin.elim0 j))
    | succ i =>
      let x₀ := Fin.init (α:=fun _ => W) x
      let d : Decision V Z := ⟨i,U.decode v i.isLt.le x₀,v i⟩
      let w := x (Fin.last i.val)
      refine ⟨.code ⟨d,⟨U.liftAt v i w,U.allowed v i w⟩⟩,?_,?_⟩
      · apply congrArg Stage.state
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact Fin.snoc_init_self (α:=fun _ => Z) (U.decode v i.isLt x)
      · rw [prev,back_succ]
        rfl
  · exact ⟨.pay ⟨i,U.decode v i.isLt.le x,v i⟩,rfl,rfl⟩
  · exact ⟨.port (U.decode v le_rfl p.1,p.2),rfl,rfl⟩

theorem ending {b : C → B} (hb : P.Honest v b) (t : Ends P) :
    ∃ e : Last P, label U e = t ∧ ∃ x, port e = U.lifted v x := by
  rcases t with ⟨c,t⟩|⟨t,j⟩
  · obtain ⟨z,hz,rfl⟩ := output_surjective (hb c).2 t
    let r : Reply P := ⟨c, b c,(hb c).1⟩
    refine ⟨.inl (z,r),rfl,.port (view U z,number P r),?_⟩
    simp only [port,lifted,U.inverse v hz]
  · exact ⟨.inr (U.decode v le_rfl t,j),
      congrArg (fun y => Sum.inr (y,j)) (U.encode_decode v le_rfl t),.port (t,j),rfl⟩

end Reader

end Exact
end DirectedSteiner.Reopt
