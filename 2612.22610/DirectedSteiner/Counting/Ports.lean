import DirectedSteiner.Counting.Graph

/-! A polynomial alternative to the binary trees in Lemma 8.2.
In each vertex gadget a directed path visits the input ports before the
output ports. The two port numbers determine the padding on a private
chain. Isolated placeholders for nonarcs are placed at level zero. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Ports

variable {X T : Type} [Fintype X]

abbrev n (X : Type) [Fintype X] := Fintype.card X

def idOf (x : X) := (Fintype.equivFin X x).val

theorem id_lt (x : X) : idOf x < n X := (Fintype.equivFin X x).isLt

theorem id_inj : Function.Injective (idOf (X:=X)) := by
  intro x y h
  exact (Fintype.equivFin X).injective (Fin.ext h)

def factor (N : ℕ) := (2*N+1)*(N+N^2)

theorem factor_pos (G : Layered X T) : 0 < factor (n X) := by
  have hn : 0 < n X := Fintype.card_pos_iff.mpr ⟨G.root⟩
  unfold factor
  positivity

variable (G : Layered X T)

def padding (e : X × X) := n X - idOf e.2 + idOf e.1

def len (e : X × X) := padding e + factor (n X) * G.price (G.rank e.1)

theorem len_pos (e : X × X) : 0 < len G e := by
  have := id_lt e.2
  unfold len padding
  omega

abbrev Track (X : Type) [Fintype X] := X × Fin (2*n X+2)
abbrev Vertex := Track X ⊕ (Σ e : X × X, Fin (len G e))
abbrev Wire := Vertex G × Vertex G

def stop (x : X) (i : Fin (2*n X+2)) : Vertex G := .inl (x,i)

def enter (e : X × X) : Vertex G :=
  stop G e.1 ⟨n X+1+idOf e.2,by have := id_lt e.2; omega⟩

def leave (e : X × X) : Vertex G :=
  stop G e.2 ⟨idOf e.1,by have := id_lt e.1; omega⟩

theorem enter_inj : Function.Injective (enter G) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  obtain ⟨hx,hy⟩ := Prod.mk.inj (Sum.inl.inj he)
  exact Prod.ext hx (id_inj (Nat.add_left_cancel (congrArg Fin.val hy)))

theorem leave_inj : Function.Injective (leave G) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  obtain ⟨hy,hx⟩ := Prod.mk.inj (Sum.inl.inj he)
  have hp := congrArg Fin.val hx
  exact Prod.ext (id_inj hp) hy

theorem separate (e f : X × X) : enter G e ≠ leave G f := by
  intro he
  have hx := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj he)).2
  change n X+1+idOf e.2 = idOf f.1 at hx
  have := id_lt f.1
  omega

def point (e : X × X) : ℕ → Vertex G
  | 0 => enter G e
  | j+1 => if hj : j < len G e then .inr ⟨e,⟨j,hj⟩⟩ else leave G e

@[simp] theorem point_start (e : X × X) : point G e 0 = enter G e := rfl

@[simp] theorem point_end (e : X × X) : point G e (len G e + 1) = leave G e := by
  simp [point]

def line (x : X) (j : Fin (2*n X+1)) : Wire G := (stop G x j.castSucc, stop G x j.succ)

def unit (e : X × X) (j : ℕ) : Wire G := (point G e j,point G e (j+1))

def base : ℕ → ℕ
  | 0 => 0
  | r+1 => base r + (2*n X+2) + factor (n X) * G.price r

theorem increasing : StrictMono (base G) := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [base]
  omega

def depth : Vertex G → ℕ
  | .inl (x,j) => base G (G.rank x) + j.val
  | .inr ⟨e,j⟩ => if G.link e.1 e.2 then
      base G (G.rank e.1) + (n X+1+idOf e.2) + (j.val+1) else 0

theorem point_depth {e : X × X} (he : G.link e.1 e.2) (j : ℕ) (hj : j ≤ len G e + 1) :
    depth G (point G e j) = base G (G.rank e.1) + (n X+1+idOf e.2) + j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [point]
    split
    · rw [depth,ite_eq_left he]
    · change base G (G.rank e.2) + idOf e.1 = _
      rw [G.up he,base]
      have := id_lt e.2
      unfold len padding at *
      omega

theorem depth_le (x : Vertex G) : depth G x ≤ base G G.height + (2*n X+1) := by
  have rail (a : X) (j : Fin (2*n X+2)) :
      depth G (stop G a j) ≤ base G G.height + (2*n X+1) :=
    Nat.add_le_add ((increasing G).monotone (G.last a)) (by omega)
  rcases x with ⟨x,j⟩|⟨e,j⟩
  · exact rail _ _
  by_cases he : G.link e.1 e.2
  · have hx := point_depth G he (len G e+1) le_rfl
    rw [point_end] at hx
    rw [depth,ite_eq_left he]
    exact (Nat.add_le_add_left (Nat.succ_le_succ j.isLt.le) _).trans
      (hx.symm.trans_le (rail _ _))
  · rw [depth,ite_eq_right he]; exact Nat.zero_le _

def Connect (p q : Vertex G) :=
  (∃ x j, (p,q) = line G x j) ∨
  (∃ e j, G.link e.1 e.2 ∧ j ≤ len G e ∧ (p,q) = unit G e j)

theorem up {p q : Vertex G} (hh : Connect G p q) : depth G q = depth G p + 1 := by
  rcases hh with ⟨x,j,he⟩|⟨e,j,he,hj,heq⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    rw [point_depth G he _ (by omega),point_depth G he _ (by omega)]
    omega

def graph : Layered (Vertex G) T where
  root := stop G G.root 0
  term := ⟨fun t => stop G (G.term t) (Fin.last _),by
    intro a b h
    exact G.term.injective (Prod.mk.inj (Sum.inl.inj h)).1⟩
  height := base G G.height + (2*n X+1)
  rank := depth G
  link := Connect G
  price _ := 1
  start := by change base G (G.rank G.root)+0 = _; rw [G.start]; rfl
  finish t := by change base G (G.rank (G.term t)) + _ = _; rw [G.finish]; rfl
  last := depth_le G
  up := up G

theorem unit_cost (A : Finset (Wire G)) : (graph G).cost A = A.card := by
  change ∑ _ ∈ A, 1 = A.card
  simp

end DirectedSteiner.Ports
