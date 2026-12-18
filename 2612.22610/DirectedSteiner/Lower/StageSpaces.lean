import DirectedSteiner.Lower.WalshSigns
import DirectedSteiner.Lower.PublicPolynomial
import Mathlib.Data.Nat.Log

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {A L L' : Type}

def cutoff (n : ℕ) := 8*(Nat.clog 2 n + 4)
def smaller (n k : ℕ) := max (cutoff n) (255*k / 256)
def rounds (n : ℕ) := 256*(Nat.clog 2 n + 1)

def atom {K : Type} [Field K] (S : Finset (Fin n)) (h : A → K) (x : Cube n × A) :=
  chi S x.1 * h x.2

def rest (n p : ℕ) [Fact p.Prime] (g : L → A → Bool) (k : ℕ) :
    Submodule (ZMod p) (Cube n × A → ZMod p) :=
  Submodule.span (ZMod p) {f | ∃ S : Finset (Fin n), S.card ≤ k ∧
    ∃ h ∈ degSpace (gens (ZMod p) g) (3*n-2*S.card), f = atom S h}

def reduces [Fact p.Prime] (c : L → A → Bool) (g : L' → A → Bool)
    (pad : Fin n → L → A → ZMod p) (k : ℕ) (f : Cube n × A → ZMod p) :=
  ∃ (F : Cube n → (Fin n → L → ZMod p) → ZMod p) (r : Cube n × A → ZMod p),
    r ∈ rest n p g k ∧ ∀ u a,
    f (u,a) = F u (expose u (fun i l => pad i l a) (fun l => c l a)) + r (u,a)


end DirectedSteiner.Fixed.Odd.Construction
