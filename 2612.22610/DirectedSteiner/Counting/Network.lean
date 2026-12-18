import DirectedSteiner.Counting.Protocol

/-! Section 8.2. States share the same vertex precisely when their
encoding prefixes agree. Private paths have a separate row per terminal. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

abbrev State (h : ℕ) (Z : Type) := Σ j : Fin (h+1), Fin j.val → Z
abbrev Decision (V : Fin h → Type) (Z : Type) := Σ i : Fin h, (Fin i.val → Z) × V i
abbrev Node (V : Fin h → Type) (Z W C : Type) :=
  State h Z ⊕ Decision V Z ⊕ Terminal h W C ⊕ (Terminal h W C × Fin (2*h))

abbrev Edge (V : Fin h → Type) (Z W C : Type) := Node V Z W C × Node V Z W C

def state (j : Fin (h+1)) (y : Fin j.val → Z) : Node V Z W C := .inl ⟨j,y⟩
def decideAt (d : Decision V Z) : Node V Z W C := .inr (.inl d)
def target (t : Terminal h W C) : Node V Z W C := .inr (.inr (.inl t))
def privateAt (t : Terminal h W C) (j : Fin (2*h)) : Node V Z W C :=
  .inr (.inr (.inr (t,j)))

def origin : Node V Z W C := state 0 Fin.elim0
def finalAt (z : Fin h → Z) : Node V Z W C := state (Fin.last h) z
def parent (d : Decision V Z) : Node V Z W C := state d.1.castSucc d.2.1
def next (d : Decision V Z) (a : Z) : Node V Z W C :=
  state d.1.succ (Fin.snoc (α:=fun _ => Z) d.2.1 a)

def paid (d : Decision V Z) : Edge V Z W C := (parent d, decideAt d)

def pipe (t : Terminal h W C) : ℕ → Node V Z W C
  | 0 => origin
  | j+1 => if hj : j < 2*h then privateAt t ⟨j,hj⟩ else target t

def first (t : Terminal h W C) : Edge V Z W C := (origin,pipe t 1)

def layer : Node V Z W C → ℕ
  | .inl s => 2*s.1.val
  | .inr (.inl d) => 2*d.1.val + 1
  | .inr (.inr (.inl _)) => 2*h+1
  | .inr (.inr (.inr p)) => p.2.val + 1

theorem pipe_layer (t : Terminal h W C) {j : ℕ} (hj : j ≤ 2*h+1) :
    layer (pipe (V:=V) (Z:=Z) t j) = j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [pipe]
    split
    · rfl
    · change 2*h+1 = _; omega

@[simp] theorem pipe_end (t : Terminal h W C) :
    pipe (V:=V) (Z:=Z) t (2*h+1) = target t := by simp [pipe]

theorem pipe_inj {t u : Terminal h W C} {j : ℕ}
    (he : pipe (V:=V) (Z:=Z) t (j+1) = pipe u (j+1)) : t = u := by
  simp only [pipe] at he
  split at he <;> simp_all [privateAt,target]

theorem paid_inj : Function.Injective (paid (V:=V) (Z:=Z) (W:=W) (C:=C)) := by
  intro d e he
  exact Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd he))

theorem first_inj : Function.Injective (first (V:=V) (Z:=Z) (W:=W) (C:=C)) := by
  intro t u he
  exact pipe_inj (j:=0) (congrArg Prod.snd he)

theorem final_inj : Function.Injective (finalAt (V:=V) (Z:=Z) (W:=W) (C:=C)) := by
  intro z y he
  simpa [finalAt,state] using he

theorem state_inj {j : Fin (h+1)} {x y : Fin j.val → Z}
    (he : state (V:=V) (W:=W) (C:=C) j x = state j y) : x = y := by
  simpa [state] using he

theorem layer_le (x : Node V Z W C) : layer x ≤ 2*h+1 := by
  rcases x with s|d|t|p
  · change 2*s.1.val ≤ _; omega
  · change 2*d.1.val + 1 ≤ _; omega
  · exact le_rfl
  · change p.2.val+1 ≤ _; omega

variable (P : Protocol V Z W C B)

def Link (x y : Node V Z W C) :=
  (∃ d, (x,y) = paid d) ∨
  (∃ d a, a ∈ P.codes d.1 d.2.2 ∧ x = decideAt d ∧ y = next d a) ∨
  (∃ z c b, b ∈ P.answers c ∧ x = finalAt z ∧ y = target (c,P.output c b z)) ∨
  (∃ t j, j ≤ 2*h ∧ x = pipe t j ∧ y = pipe t (j+1))

theorem step {x y : Node V Z W C} (he : P.Link x y) : layer y = layer x + 1 := by
  rcases he with ⟨d,he⟩|⟨d,a,_,rfl,rfl⟩|⟨z,c,b,_,rfl,rfl⟩|⟨t,j,hj,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  · change 2*(d.1.val+1) = 2*d.1.val+1+1
    omega
  · rfl
  · rw [pipe_layer t (by omega),pipe_layer t (by omega)]

variable [Fintype W]

def price (h : ℕ) (W : Type) [Fintype W] (j : ℕ) :=
  if j % 2 = 0 ∧ j / 2 < h then Fintype.card W ^ (h-1-j/2) else 0

def fee (W : Type) [Fintype W] (i : Fin h) := Fintype.card W ^ (h-1-i.val)

theorem price_even {i : ℕ} (hi : i < h) :
    price h W (2*i) = Fintype.card W ^ (h-1-i) := by
  rw [price,ite_eq_left (by omega),show 2*i/2=i by omega]

theorem price_odd (i : ℕ) : price h W (2*i+1) = 0 := by
  rw [price,ite_eq_right (by omega)]

def graph : Layered (Node V Z W C) (Terminal h W C) where
  root := origin
  term := ⟨target,by intro a b he; simpa [target] using he⟩
  height := 2*h+1
  rank := layer
  link := P.Link
  price := price h W
  start := rfl
  finish _ := rfl
  last := layer_le
  up := P.step

theorem feasible [Fintype Z] [Fintype C] [∀ i, Fintype (V i)] : P.graph.Spans P.graph.arcs := by
  intro t
  have step' (j : ℕ) (hj : j ≤ 2*h+1) : Reach P.graph.root P.graph.arcs (pipe t j) := by
    induction j with
    | zero => exact .root
    | succ j ih =>
      apply Reach.step (ih (by omega))
      exact P.graph.mem_arcs.mpr (Or.inr (Or.inr (Or.inr ⟨t,j,by omega,rfl,rfl⟩)))
  have h' := step' _ le_rfl
  rw [pipe_end] at h'
  exact h'

end DirectedSteiner.Protocol
