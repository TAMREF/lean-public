import DirectedSteiner.Lower.ShortLaws
import DirectedSteiner.Lower.CompactReaders
import DirectedSteiner.SAT.Gap

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {s U : ℕ}

structure Model (s U : ℕ) where
  K : Type
  fld : Field K
  binary : CharP K 2
  elems : Fintype K
  E : K ≃ (Fin (bits s) → Bit)
  N : Nodes K (bits s * 2) U
  B : Fixed.Compact.Batch (Index K (bits s) (bits s))

attribute [instance] Model.fld Model.binary Model.elems

def book2 (F : Formula s) (hs : 0 < s) : Book F (bits s) 2 where
  label := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact F.occ_size.trans ((show 3*s ≤ 4*s by omega).trans (order_lower s))))
  positive := by have := bits_lower hs; omega
  base := by decide

variable (B : Model s U) (F : Formula s) (h : ℕ) [NeZero h] (hs : 0 < s)

abbrev Z := Input B.B.Z (bits s * 2) U (bits s)
abbrev W := Output B.B.W (bits s * 2) U (bits s)
abbrev C := Test B.K (bits s) U

def poly : Family (F.Choice (h:=h)) B.K (bits s) (bits s * 2) where
  localPoly := (book2 F hs).localPoly B.K
  bound := (book2 F hs).local_degree B.K

def reduction := game (poly B F h hs) B.N B.E B.B.R
abbrev Edges := (reduction B F h hs).UnitEdge

def extract (X : Finset (Edges B F h hs)) :=
  let P := reduction B F h hs
  (P.inspect (P.denormalize X)).image F.recover

theorem laws :
    (reduction B F h hs).Laws (honestRate (bits s*2) (order s) U)
      (falseRate (bits s*2) (order s) U) := by
  have hK : Fintype.card B.K = order s := field_size B.E
  rw [← hK]
  exact short_laws (poly B F h hs) B.N B.E B.B.R (NeZero.pos h)
    (by have := bits_lower hs; omega)

theorem identity (v : F.Plan h) : (reduction B F h hs).witness v ↔ F.consistent v := by
  exact (book2 F hs).identity B.K v

end DirectedSteiner.SAT.Short
