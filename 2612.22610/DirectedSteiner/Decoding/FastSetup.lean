import DirectedSteiner.Decoding.FastWindow
import DirectedSteiner.Lower.FullRange

/-! A family of finite-field protocols chosen independently of the solver and the input matrix. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Decoding.Fast
open Tradeoff Fixed.Syndrome

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

structure Setup (D s u : ℕ) where
  K : Type
  Z : Type
  W : Type
  [field : Field K]
  [finiteK : Fintype K]
  [finiteZ : Fintype Z]
  [finiteW : Fintype W]
  [eqW : DecidableEq W]
  d : ℕ
  m : ℕ
  l : ℕ
  μ : ℕ
  z : ℕ
  f : ZMod 2 →+* K
  code : Fixed.Code K (d*2) u m
  enc : K ↪ Fixed.Vec Fixed.Bit l
  reader : Fixed.Reader (Fixed.Index K d l) Z W
  hl : 0 < l
  hq : 2*(d*2) ≤ Fintype.card K
  slots : s ≤ 2^d*u
  length : m ≤ μ*u
  alphabet : Fintype.card Z ≤ 2^z
  cost : Fixed.loss d l μ z ≤ expense D s


attribute [instance] Setup.field Setup.finiteK Setup.finiteZ Setup.finiteW Setup.eqW

variable {D s u r : ℕ} {B : Bounds}

def attempt (P : Setup D s u) (A : Algorithm B) (h : ℕ) (hp : 2 ≤ h)
    {V : Fin h → Type} [∀ i, Fintype (V i)] (X : ∀ i, V i → Fin s → ZMod 2) :=
  let X' := fun i v => Fixed.pad P.f P.slots (X i v)
  let G := P.code.game X' P.enc P.reader
  let run := A.operate G.unitGraph ⟨Ports.degree _,Ports.unit_cost _,G.unit_feasible,
    (P.code.laws X' P.enc P.reader (by omega) P.hl P.hq).terminals⟩
  run.inspect (fun U => (G.inspect (G.denormalize U)).Nonempty)
    (P.code.work X' P.enc P.reader (2^(3*SAT.blocks s h))) (some (2^cap D s))

def candidates (D s : ℕ) :=
  ((range (s+1)) ×ˢ range (s+1)).filter fun i => fits D s i.1 i.2

def batch (get : ∀ u, 0 < u → Setup D s u) (A : Algorithm B) (hr : r ≤ s)
    (v : ℕ) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2) :=
  Decision.combine fun i : candidates D s =>
    let hf := (mem_filter.mp i.property).2
    let hp : 0 < i.val.1 := lt_of_lt_of_le (by decide : 0 < 2) hf.1
    let g := (balanced hp s).choose
    Decision.combine fun w : ↥(weights g v) =>
      attempt (get i.val.2 hf.2.2.1) A i.val.1 hf.1
        (V:=fun j => ↥(choices g w.val j))
        (fun j x => embed hr (entry Y b hp j x.val))

def solve {s₁ : ℕ} (get : ∀ s, s₁ ≤ s → ∀ u, 0 < u → Setup D s u)
    (A : Algorithm B) (hr : r ≤ s) (v : ℕ) (Y : Fin s → Fin r → ZMod 2)
    (b : Fin r → ZMod 2) (s₀ : ℕ) :=
  if h : s₁ ≤ s ∧ s₀ ≤ s then batch (get s h.1) A hr v Y b else brute v Y b

end DirectedSteiner.Decoding.Fast
