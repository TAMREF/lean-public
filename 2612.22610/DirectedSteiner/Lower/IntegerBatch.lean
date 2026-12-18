import DirectedSteiner.Lower.IntegerRange
import DirectedSteiner.Lower.CompactReaders

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Compact
open Filter Lower Transfer
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

structure IntegerKit (a b p G : ℕ) where
  q : ℕ
  prime : q.Prime
  large : 4*p*p^40 < q
  small : q ≤ 8*p*p^40
  fieldSize : 8*(dim p*2+1) ≤ q-1
  positive : 0 < fieldBits q
  fit : p^4 ≤ 2^dim p
  K : Type
  fld : Field K
  fin : Fintype K
  tower : Tower K q
  f : ZMod q →+* K
  inj : Function.Injective f
  E : K ↪ Vec Bit (fieldBits q)
  B : Batch (Index K (dim p) (fieldBits q))
  fraction : Fraction B a b
  cost : loss (dim p) (fieldBits q) (factor p) B.z ≤ G

attribute [instance] IntegerKit.fld IntegerKit.fin

variable {a b : ℕ}

theorem integer_batch (src : Source a b) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p : ℕ in atTop, 2 ≤ p ∧
      1 ≤ rapidLoss A p ∧ rapidLoss A p ≤ p ∧ Nonempty (IntegerKit a b p (rapidLoss A p)) := by
  obtain ⟨C,hC,hsource⟩ := src
  obtain ⟨A,hA,estimate⟩ := compact_estimate C hC
  refine ⟨A,hA,?_⟩
  filter_upwards [integer_range,compact_small hA,eventually_ge_atTop (2:ℕ)]
    with p hr hs hp
  obtain ⟨q,hq,large,small,fieldSize,positive,fit,hl,hu,cost⟩ := hr
  let _ : Fact q.Prime := ⟨hq⟩
  let K := GaloisField q 2
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = q^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card q 2 (by decide)
  obtain ⟨T⟩ := all_spaces hq.two_le hK
  obtain ⟨f,hf⟩ := integer_embedding hq T
  have he : Nonempty (K ↪ Vec Bit (fieldBits q)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [hK,Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2]
    exact Nat.le_pow_clog (by decide : 1 < 2) _
  obtain ⟨E⟩ := he
  have hJ : Fintype.card (Index K (dim p) (fieldBits q)) = (q^2)^dim p * fieldBits q := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,hK]
  obtain ⟨B,hfrac,hz⟩ := hsource _ (hl.trans_eq hJ.symm)
  rw [hJ] at hz
  have hcost := (cost B.z).trans (estimate p _ B.z hp hl hu hz)
  exact ⟨hp,hs.1,by omega,⟨⟨q,hq,large,small,fieldSize,positive,fit,K,
    inferInstance,inferInstance,T,f,hf,E,B,hfrac,hcost⟩⟩⟩

end DirectedSteiner.Fixed.Compact
