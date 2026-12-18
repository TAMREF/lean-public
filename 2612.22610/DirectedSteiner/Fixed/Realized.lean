import DirectedSteiner.Fixed.PrimeFields
import DirectedSteiner.Fixed.AllSpaces

/-! Finite-tape bounds over concrete finite fields of the prescribed orders. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Transfer
open Tradeoff

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

def realizedIntegerRun {B : Bounds} (p d b q : ℕ) (S : Algorithm B) :=
  ∃ hprime : q.Prime,
  letI : Fact q.Prime := ⟨hprime⟩
  ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = q^2 ∧
    ∃ f : ZMod q →+* K, Function.Injective f ∧ ∃ (E : K ↪ Vec Bit (fieldBits q)) (hp : 2 ≤ p)
      (hl : 0 < fieldBits q) (hq : 2*(d*b) ≤ Fintype.card K),
    ∀ᶠ N : ℕ in atTop,
      let w := width p (loss d (fieldBits q) (68*(d*b+1)^2) (readerBits d q)) N
      ∃ (m : ℕ) (A : Code K (d*b) w m) (hslots : digits p N ≤ b^d*w),
        ∀ {V : Fin p → Type} [∀ i, Fintype (V i)], (∀ i, Fintype.card (V i) ≤ N) →
        ∀ (x : ∀ i, V i → ℤ) (t : ℤ), (∀ i v, |x i v| ≤ (N:ℤ)^p) →
          |t| ≤ (p:ℤ)*N^p →
          let X := fun (j : Integer.Trial p (digits p N)) (i : Fin p) (v : V i) =>
            pad f hslots (Integer.vector (p^40) q (by omega : 0 < p)
              (t + (p:ℤ)*N^p).toNat j i (x i v + (N:ℤ)^p).toNat)
          let D := trials A E (table K d q) S X N hp hl hq
          solves (∃ v : History V, (∑ i, x i (v i)) = t) D ∧
          (S.Deterministic → D.Deterministic) ∧ ∀ t, (D.steps t)^3 ≤ N^p

def realizedSyndromeRun {B : Bounds} (p d b q : ℕ) (β : ℝ) (S : Algorithm B) :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = q^2 ∧
    ∃ f : ZMod 2 →+* K, Function.Injective f ∧ ∃ (E : K ↪ Vec Bit (fieldBits q)) (hp : 2 ≤ p)
      (hl : 0 < fieldBits q) (hq : 2*(d*b) ≤ Fintype.card K),
    ∀ᶠ s : ℕ in atTop,
      let l := (s+p-1)/p
      let N := 2^l
      let w := width p (loss d (fieldBits q) (q^3) (readerBits d q)) N
      ∃ (m : ℕ) (A : Code K (d*b) w m) (g : Fin s → Fin p),
        (∀ i, (Syndrome.part g i).card ≤ l) ∧
        ∀ r : ℕ, r ≤ s → ∃ hslots : r ≤ b^d*w,
        ∀ (v : ℕ) (Y : Fin s → Vec (ZMod 2) r) (t : Vec (ZMod 2) r),
          let X := fun (u : ↥(Syndrome.weights g v)) (i : Fin p) (D : ↥(Syndrome.choices g u.val i)) =>
            pad f hslots (Syndrome.entry Y t (by omega : 0 < p) i D.val)
          let D := trials A E (table K d q) S X N hp hl hq
          solves (∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = t) D ∧
          (S.Deterministic → D.Deterministic) ∧ ∀ t, (D.steps t : ℝ) ≤ two (β*s)

theorem realized_degree {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) :
    ∀ᶠ a : ℕ in atTop, ∃ p d b q s : ℕ, Even p ∧ 2412*a ≤ p ∧
      0 < d ∧ 0 < b ∧ q.Prime ∧ 4*p*p^40 < q ∧ 0 < s ∧
      ∀ {B : Bounds} (S : Algorithm B) (C : ℕ),
        (∀ n k : ℕ, 0 < n → two (B.tau n k) ≤ ((C*n^a:ℕ):ℝ)) →
        (∀ n k : ℕ, 0 < n → B.ratio n k ≤ ratio a ν n) →
        realizedIntegerRun p d b q S ∧ realizedSyndromeRun p d b (2^s) β S := by
  filter_upwards [degree hν hβ] with a ha
  obtain ⟨p,d,b,q,s,hpar,hp,hd,hb,hq,hlarge,hs,hrun⟩ := ha
  refine ⟨p,d,b,q,s,hpar,hp,hd,hb,hq,hlarge,hs,?_⟩
  intro B S C ht hr
  obtain ⟨hint,hsyn⟩ := hrun S C ht hr
  constructor
  · obtain ⟨hprime,hi⟩ := hint
    let _ : Fact q.Prime := ⟨hprime⟩
    let K := GaloisField q 2
    let _ : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = q^2 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card q 2 (by decide)
    obtain ⟨T⟩ := all_spaces hprime.two_le hK
    obtain ⟨f,hf⟩ := integer_embedding hprime T
    exact ⟨hprime,K,inferInstance,inferInstance,hK,f,hf,hi K ⟨T⟩ f⟩
  · let K := GaloisField 2 (s*2)
    let _ : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = (2^s)^2 := by
      rw [← Nat.card_eq_fintype_card,← pow_mul]
      exact GaloisField.card 2 (s*2) (by positivity)
    have hq' : 2 ≤ 2^s := Nat.le_self_pow hs.ne' _
    obtain ⟨T⟩ := all_spaces hq' hK
    obtain ⟨f,hf⟩ := syndrome_embedding T
    exact ⟨K,inferInstance,inferInstance,hK,f,hf,hsyn K ⟨T⟩ f⟩

end DirectedSteiner.Fixed.Transfer
