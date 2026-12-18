import GroupSteiner.CompressedTour.Graph

/-! Recursion on the allowance for a staged choice of boundaries, and on
height for the nested interval problems. No unknown tour is an input. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} {X : Space V} {C : Layout} {d h s : ℕ}

structure Block (X : Space V) (C : Layout) (d : ℕ) where
  start : V
  stop : V
  budget : ℕ
  fits : X.dist start stop ≤ (budget:ℝ)*C.unit d

def Gap.block (g : Gap X C d) : Block X C d :=
  ⟨g.left.label,g.right.label,g.right.spent-g.left.spent,g.pays.link⟩

def Gap.inner (g : Gap X C d) :=
  1 ≤ g.left.pos ∧ g.left.pos ≤ C.P.q ∧ g.right.pos = g.left.pos+1

def Block.full (b : Block X C (d+1)) (hc : b.budget ≤ C.cap) : Gap X C d where
  left := ⟨0,b.start,0⟩
  right := ⟨C.P.q+2,b.stop,C.P.q*b.budget⟩
  ordered := by dsimp; omega
  last := le_rfl
  cap := Nat.mul_le_mul_left _ hc
  pays := by
    have hf := b.fits
    rw [C.unit_succ] at hf
    simp only [Pays,Nat.cast_zero,zero_mul,add_zero,Nat.cast_mul]
    exact hf.trans_eq (by ring)

abbrev Next (X : Space V) (C : Layout) (d : ℕ) (G : Type) :=
  (s : ℕ) → Block X C d → Problem C.P G s

variable [Fintype V] (u : V) (child : Next X C d G)

def ordinary (s : ℕ) (g : Gap X C d) : Problem C.P G s :=
  if g.inner then child s g.block else .leaf ∅

def stage (s h : ℕ) (hh : C.P.p ≤ h) (g : Gap X C d) : Problem C.P G s :=
  if hs : h ≤ s then
    .node (g.graph u h) (g.graph_bounds u h hh) hs (fun e =>
      let a := g.piece u h e
      if e.val.2 = true then stage (s-h) (2*h) (by omega) a
      else ordinary child (s-h) a)
  else .leaf ∅
termination_by s
decreasing_by have := C.P.hp; omega

def interval (atVertex : V → Finset G) : (d : ℕ) → Next X C d G
  | 0, _, b => .leaf (atVertex b.start)
  | d+1, s, b =>
    if hc : b.budget ≤ C.cap then
      stage b.start (interval atVertex d) s C.P.p le_rfl (b.full hc)
    else .leaf ∅

def rootBlock (X : Space V) (C : Layout) (r : V) : Block X C C.D :=
  ⟨r,r,C.cap,by rw [X.self]; exact mul_nonneg (by positivity) (C.unit_pos _).le⟩

def problem (X : Space V) (C : Layout) (atVertex : V → Finset G) (r : V) :=
  interval atVertex C.D C.P.S (rootBlock X C r)

end GroupSteiner.Tour
