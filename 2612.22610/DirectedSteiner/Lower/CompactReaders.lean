import DirectedSteiner.Lower.OddShort
import DirectedSteiner.Fixed.ShortReader

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Compact

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

structure Batch (J : Type) where
  Z : Type
  W : Type
  [fz : Fintype Z]
  [fw : Fintype W]
  [dw : DecidableEq W]
  z : ℕ
  R : Reader J Z W
  length : Fintype.card Z ≤ 2^z

attribute [instance] Batch.fz Batch.fw Batch.dw

def Fraction {J : Type} (B : Batch J) (a b : ℕ) :=
  ∀ x i β, x i ≠ β → ((B.R.entries x).image (B.R.ask i β)).card * b =
    Fintype.card B.W * a

def Source (a b : ℕ) := ∃ C : ℝ, 0 < C ∧ ∀ (J : Type) [Fintype J],
  2 ≤ Fintype.card J → ∃ B : Batch J,
    Fraction B a b ∧ (B.z:ℝ) ≤ two (C * Binary.Design.psiOne (Fintype.card J))

theorem binary_source : Source 1 2 := by
  obtain ⟨C,hC,H⟩ := Binary.Design.short_reader
  refine ⟨C,hC,?_⟩
  intro J _ hJ
  obtain ⟨U,T,fu,ft,du,A,Δ,D,hcost,_,R,_,_,_,hfalse⟩ := H J hJ
  let : Fintype U := fu
  let : Fintype T := ft
  let : DecidableEq U := du
  let z := 1 + Fintype.card U + Fintype.card T
  have hz : Fintype.card (Binary.Entry U T) ≤ 2^z := by
    simp only [Binary.Entry,Binary.Address,Binary.Answer,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fun,Bit,Clique.Bit,ZMod.card,z,pow_add,pow_one,mul_assoc]
    exact le_rfl
  let B : Batch J := ⟨_,_,z,R,hz⟩
  refine ⟨B,?_,hcost⟩
  intro x i β h
  change ((R.entries x).image (R.ask i β)).card * 2 =
    Fintype.card (Binary.Output U) * 1
  rw [hfalse x i β h]
  simp [Binary.Output,Binary.Address,Bit,Clique.Bit]

theorem odd_source : Source 4 9 := by
  obtain ⟨C,hC,H⟩ := Odd.Construction.odd_short_reader
  refine ⟨C,hC,?_⟩
  intro J _ hJ
  obtain ⟨n,p,hp,Ω,fo,ho,d,e,α,τ,A,V,_,_,_,hz,hlen,_,R,_,_,_,hfalse⟩ := H J hJ
  let : Fact p.Prime := hp
  let : Fintype Ω := fo
  let : DecidableEq Ω := d
  let B : Batch J := ⟨_,_,Odd.Construction.wireBits n,R,hlen⟩
  refine ⟨B,?_,hz⟩
  intro x i β h
  change ((R.entries x).image (R.ask i β)).card * 9 =
    Fintype.card (Fin 2 → Odd.Output Ω) * 4
  rw [hfalse x i β h,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  ring

end DirectedSteiner.Fixed.Compact
