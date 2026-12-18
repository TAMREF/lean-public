import DirectedSteiner.Lower.PathCosts
import DirectedSteiner.Rounding.Flow

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

abbrev Prefixes (X : Type) [Fintype X] (H : ℕ) :=
  ↥((range (H+1)).biUnion (words X))
abbrev PathIndex (X : Type) [Fintype X] (H : ℕ) :=
  (X × X) ⊕ (X × X) ⊕ (Prefixes X H × (Unit ⊕ X ⊕ X ⊕ X))
abbrev PathVec (X : Type) [Fintype X] (H : ℕ) := PathIndex X H → ℝ

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X T)

def unpack (z : PathVec X G.height) : Allocation X where
  cap w := if h : w ∈ (range (G.height+1)).biUnion (words X)
    then z (.inr (.inr (⟨w,h⟩,.inl ()))) else 0
  mass w v := if h : w ∈ (range (G.height+1)).biUnion (words X)
    then z (.inr (.inr (⟨w,h⟩,.inr (.inl v)))) else 0

def pack (x : X × X → ℝ) (a : Allocation X) : PathVec X G.height
  | .inl e => x e
  | .inr (.inl e) => if e ∈ G.arcs then x e - pathCharge G a e else 0
  | .inr (.inr (p,.inl _)) => a.cap p.val
  | .inr (.inr (p,.inr (.inl v))) => a.mass p.val v
  | .inr (.inr (p,.inr (.inr (.inl v)))) => a.cap p.val - a.mass p.val v
  | .inr (.inr (p,.inr (.inr (.inr v)))) =>
    if p.val.length < G.height then a.cap p.val - a.cap (v::p.val) else 0

def equations (z : PathVec X G.height) (r : ℝ) : Prop :=
  let a := unpack G z
  z = pack G (fun e => z (.inl e)) a ∧
  a.cap [] = r ∧ (∀ t ∈ (net G).terminals, a.mass [] t = r) ∧
  (∀ p : List X, p.length < G.height → a.mass p = ∑ v : X, a.mass (v::p)) ∧
  (∀ p : List X, p.length = G.height → ∀ t,
    a.mass p t = if t = atEnd G.root p then a.cap p else 0) ∧
  (∀ p : List X, p.length ≤ G.height → ∀ t ∉ (net G).terminals, a.mass p t = 0) ∧
  supported G a

end DirectedSteiner.Lower.Flow
