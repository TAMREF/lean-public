import DirectedSteiner.Counting.Network

/-! Read the choices on a path, and compare two path prefixes at a merge. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

def row (z : Fin h → Z) (j : ℕ) (hj : j ≤ h) : Node V Z W C :=
  state ⟨j,by omega⟩ (restrictTo z j hj)

def action (z : Fin h → Z) (i : Fin h) (v : V i) : Decision V Z :=
  ⟨i, restrictTo z i.val i.isLt.le,v⟩

theorem row_zero (z : Fin h → Z) : row (V:=V) (W:=W) (C:=C) z 0 (Nat.zero_le _) = origin := by
  unfold row origin
  exact congrArg (state 0) (funext fun j => Fin.elim0 j)

theorem row_end (z : Fin h → Z) : row (V:=V) (W:=W) (C:=C) z h le_rfl = finalAt z := rfl

theorem advance (z : Fin h → Z) (i : Fin h) (v : V i) :
    next (W:=W) (C:=C) (action z i v) (z i) = row z (i.val+1) i.isLt := by
  unfold next action row
  apply congrArg (state i.succ)
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

theorem next_same {d e : Decision V Z} {a b : Z}
    (he : next (W:=W) (C:=C) d a = next e b) :
    d.1 = e.1 ∧ parent (W:=W) (C:=C) d = parent e ∧ a = b := by
  rcases d with ⟨i,x,v⟩
  rcases e with ⟨j,y,w⟩
  have ij : i.succ = j.succ := (Sigma.mk.inj (Sum.inl.inj he)).1
  obtain rfl := Fin.succ_injective _ ij
  have hh : Fin.snoc (α:=fun _ => Z) x a = Fin.snoc (α:=fun _ => Z) y b := state_inj he
  have hl := congrFun hh (Fin.last i.val)
  simp only [Fin.snoc_last] at hl
  have hx : x = y := by
    funext k
    simpa only [Fin.snoc_castSucc] using congrFun hh k.castSucc
  subst y
  exact ⟨rfl,rfl,hl⟩

theorem next_row {z : Fin h → Z} {i : Fin h} {d : Decision V Z} {a : Z}
    (he : next (W:=W) (C:=C) d a = row z (i.val+1) i.isLt) :
    ∃ v : V i, d = action z i v ∧ a = z i := by
  rcases d with ⟨j,x,v⟩
  have ij : j.succ = i.succ := (Sigma.mk.inj (Sum.inl.inj he)).1
  obtain rfl := Fin.succ_injective _ ij
  rw [← advance z j v] at he
  obtain ⟨_,hp,ha⟩ := next_same he
  have hx : x = restrictTo z j.val j.isLt.le := state_inj hp
  subst x
  exact ⟨v,rfl,ha⟩

variable (P : Protocol V Z W C B)

def Step (A : Finset (Edge V Z W C)) (z : Fin h → Z) (i : Fin h) (v : V i) :=
  z i ∈ P.codes i v ∧ paid (action z i v) ∈ A ∧
    (decideAt (action z i v),row z (i.val+1) i.isLt) ∈ A

def Path (A : Finset (Edge V Z W C)) (z : Fin h → Z) (v : History V) :=
  ∀ i, P.Step A z i (v i)

variable {P} {A : Finset (Edge V Z W C)} {z y : Fin h → Z} {v w : History V}

theorem Path.compatible (q : P.Path A z v) : P.Compatible v z := fun i => (q i).1

theorem Path.at_row (q : P.Path A z v) (n : ℕ) (hn : n ≤ h) :
    Reach origin A (row z n hn) := by
  induction n with
  | zero => rw [row_zero]; exact .root
  | succ n ih =>
    let i : Fin h := ⟨n,hn⟩
    exact .step (.step (ih (Nat.le_of_succ_le hn)) (q i).2.1) (q i).2.2

theorem Path.reaches (q : P.Path A z v) : Reach origin A (finalAt z) :=
  q.at_row h le_rfl

theorem Path.agree (hz : P.Path A z v) (hy : P.Path A y w) (hA : UniqueParents A)
    {i : Fin h} (hd : action z i (v i) = action y i (w i)) : Agrees v w i := by
  have ha : (restrictTo z i.val i.isLt.le, v i) = (restrictTo y i.val i.isLt.le, w i) := by
    simpa only [action,Sigma.mk.injEq,heq_eq_eq,true_and] using hd
  intro j hj
  rcases hj.eq_or_lt with hj|hj
  · subst j; exact (Prod.mk.inj ha).2
  have he : row (V:=V) (W:=W) (C:=C) z (j.val+1) j.isLt = row y (j.val+1) j.isLt := by
    unfold row
    apply congrArg (state _)
    funext k
    exact congrFun (Prod.mk.inj ha).1 ⟨k.val,by omega⟩
  have hf := (hz j).2.2
  rw [he] at hf
  have hd' := hA hf (hy j).2.2
  have he' : (restrictTo z j.val j.isLt.le,v j) = (restrictTo y j.val j.isLt.le,w j) := by
    simpa only [decideAt,action,Sum.inr.injEq,Sum.inl.injEq,Sigma.mk.injEq,heq_eq_eq,true_and] using hd'
  exact (Prod.mk.inj he').2

theorem Path.unique (hz : P.Path A z v) (hy : P.Path A z w) (hA : UniqueParents A) : v = w := by
  funext j
  have hd := hA (hz j).2.2 (hy j).2.2
  simpa [decideAt,action] using hd

end DirectedSteiner.Protocol
