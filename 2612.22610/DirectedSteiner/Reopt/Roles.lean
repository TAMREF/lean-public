import DirectedSteiner.Reopt.Prefix

/-! Distinct permitted extensions of a fixed decision have distinct projected exits. Its public response slots are assigned injectively. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}

variable [Fintype C] (U : Reader P)

theorem aligned (a : Route P) :
    prev P (showAt U (dest a)) = (source a).map (showAt U) := by
  rcases a with _|d|⟨⟨i,x,v⟩,z⟩|p
  · rfl
  · rfl
  · simp only [source,dest,showAt,prev,back_succ,Option.map_some]
    congr 3
    funext j
    simp only [Fin.init,readPrefix,Fin.snoc_castSucc]
    rfl
  · rfl

theorem same_code {d : Decision V Z} {a b : {z // z ∈ P.codes d.1 d.2.2}}
    (he : showAt U (dest (.code ⟨d,a⟩)) = showAt U (dest (.code ⟨d,b⟩))) : a = b := by
  rcases d with ⟨i,x,v⟩
  have hh : readPrefix U (Nat.le_of_lt_succ i.succ.isLt)
      (Fin.snoc (α:=fun _ => Z) x a.val) =
      readPrefix U (Nat.le_of_lt_succ i.succ.isLt) (Fin.snoc (α:=fun _ => Z) x b.val) :=
    eq_of_heq (Sigma.mk.inj (Stage.state.inj he)).2
  have ht := congrFun hh (Fin.last i.val)
  simp only [readPrefix,Fin.snoc_last] at ht
  exact Subtype.ext ((U.bij i v).injOn a.property b.property ht)

theorem distinct (a b : Route P) (hs : source a = source b)
    (hn : ¬ unary P (showAt U (dest a))) (he : showAt U (dest a) = showAt U (dest b)) : a = b := by
  rcases a with _|d|⟨d,x⟩|⟨z,j⟩ <;> rcases b with _|e|⟨e,y⟩|⟨w,k⟩ <;>
    simp [source] at hs
  · rfl
  · exact (hn trivial).elim
  · subst e
    rw [same_code U he]
  · cases he
  · obtain rfl := hs
    have hj : j = k := congrArg Prod.snd (Stage.port.inj he)
    rw [hj]

theorem end_distinct (b c : Last P) (hs : port b = port c)
    (he : label U b = label U c ∨ ((label U b).isLeft = true ∧ (label U c).isLeft = true)) :
    b = c := by
  rcases b with ⟨z,a⟩|p <;> rcases c with ⟨w,b⟩|q <;> simp [port] at hs
  · obtain ⟨rfl,hh⟩ := hs
    rw [hh]
  · simp [label] at he
  · simp [label] at he
  · rw [hs]

variable [Fintype W]
theorem laws [Nonempty W] : (layout U).Laws where
  last := by
    rintro (⟨j,x⟩|⟨i,x⟩|p) <;> simp only [layout,level] <;> omega
  up := by
    rintro (⟨j,x⟩|⟨i,x⟩|p)
    · induction j using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [layout,level,prev,back_succ,time_some,Fin.val_succ]
        omega
    · rfl
    · rfl
  endpt := by rintro (t|p) <;> rfl
  child := child
  entry := fun _ _ hx hy => (prev_none hx).trans (prev_none hy).symm
  unary := fun _ _ => single
  privateReal := by
    rintro (⟨c,t⟩|p) (⟨d,u⟩|q) <;> simp [layout,post]
    grind
  step := aligned U
  final := by rintro (p|p) <;> rfl
  aux := by rintro (p|p) <;> simp [layout,label,post,port,showAt]
  distinct := distinct U
  exits := end_distinct U

end Exact
end DirectedSteiner.Reopt
