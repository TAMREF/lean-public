import Mathlib.Data.Nat.Log
import DirectedSteiner.Lower.PrizeTrial

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

abbrev Scales := Finset (ℝ × ℝ × ℝ)

def exactScales (B : ℕ) : Scales :=
  (range (Nat.log 2 B + 1)).image fun i =>
    ((B:ℝ) - 2^i, 4 * 2^i, 2^i)

def relaxedScales (B ε : ℝ) : Scales := {(B,B,ε*B)}

def options (G : Net V) (c : Cost V) (f : V → ℕ) (k j : ℕ) (s : Scales) : Finset (Arcs V) :=
  {∅, free G c} ∪ univ.biUnion fun v =>
    {G.route c G.root v, G.route c G.root v ∪ free G c} ∪
    s.biUnion fun w => (Icc 1 (2*k^2)).image fun q : ℕ =>
      trial G c f k j v w.1 w.2.1 w.2.2 q

def candidates (G : Net V) (c : Cost V) (p : V → ℝ) (k j : ℕ) (B : ℝ) (s : Scales) :=
  insert (∅ : Arcs V) (G.terminals.biUnion fun t =>
    options G c (floorPrize (p t) k (restricted G c B p)) k j s)

def search (G : Net V) (c : Cost V) (p : V → ℝ) (k j : ℕ) (B cap : ℝ) (s : Scales) :=
  let pool := (candidates G c p k j B s).filter fun A => A ⊆ G.arcs ∧ c.bill A ≤ cap
  if h : pool.Nonempty then (exists_max_image pool (value G p) h).choose else ∅

def guarantee (G : Net V) (c : Cost V) (p : V → ℝ) (B cap β : ℝ) (Y : Arcs V) :=
  Y ⊆ G.arcs ∧ c.bill Y ≤ cap ∧
  ∀ A ⊆ G.arcs, c.bill A ≤ B → value G p A ≤ β * value G p Y

def handles (G : Net V) (c : Cost V) (k j : ℕ) (B cap β : ℝ) (s : Scales) :=
  ∀ f : V → ℕ, (∑ v ∈ G.terminals, f v) ≤ 2*k^2 →
    ∀ A ⊆ G.arcs, c.bill A ≤ B →
      ∃ Y ∈ options G c f k j s,
        Y ⊆ G.arcs ∧ c.bill Y ≤ cap ∧
        value G (fun t => f t) A ≤ β * value G (fun t => f t) Y


end DirectedSteiner.Rounding.Prize
