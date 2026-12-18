import DirectedSteiner.Fixed.EndToEnd
import DirectedSteiner.Fixed.Orders
import DirectedSteiner.Fixed.ReaderSize

/-! Degree transfers. The tables are the existing binary matching-vector
construction. The choice of field orders, table sizes and list counts
is independent of both the input instance and the solver. The geometric
data of the existing tower interface remain explicit. -/

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Transfer
open Tradeoff

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def table (K : Type) [Fintype K] (d q : ℕ) :=
  standard (Index K d (fieldBits q)) (Encoding.matching _)

variable {B : Bounds}

def integerRun (p d b q : ℕ) (S : Algorithm B) :=
  ∃ hprime : q.Prime,
  letI : Fact q.Prime := ⟨hprime⟩
  ∀ (K : Type) [Field K] [Fintype K], Nonempty (Tower K q) →
    ∀ f : ZMod q →+* K, ∃ (E : K ↪ Vec Bit (fieldBits q)) (hp : 2 ≤ p)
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

def syndromeRun (p d b q : ℕ) (β : ℝ) (S : Algorithm B) :=
  ∀ (K : Type) [Field K] [Fintype K], Nonempty (Tower K q) →
    ∀ f : ZMod 2 →+* K, ∃ (E : K ↪ Vec Bit (fieldBits q)) (hp : 2 ≤ p)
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


private theorem bits_enough (X : Type) (f g : Fintype X) :
    @Fintype.card X f ≤ 2 ^ Nat.clog 2 (@Fintype.card X g) := by
  rw [Subsingleton.elim f g]
  exact Nat.le_pow_clog (by decide : 1 < 2) _

private theorem field_data {K : Type} [Field K] [Fintype K] {q : ℕ}
    (T : Tower K q) (hq : 2 ≤ q) (d : ℕ) :
    Nonempty (K ↪ Vec Bit (fieldBits q)) ∧ 0 < fieldBits q ∧
    Fintype.card (Encoding.Code (Encoding.Dimensions
      (Fintype.card (Index K d (fieldBits q))))) ≤ 2^readerBits d q := by
  have hq' : 1 < q^2 := Nat.one_lt_pow (by decide) hq
  refine ⟨Function.Embedding.nonempty_of_card_le ?_,Nat.clog_pos (by decide) hq',?_⟩
  · rw [fieldBits,T.order,Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2]
    exact Nat.le_pow_clog (by decide : 1 < 2) _
  · have he : Fintype.card (Index K d (fieldBits q)) = (q^2)^d * fieldBits q := by
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,T.order]
    rw [he,readerBits,Encoding.length]
    exact bits_enough _ _ _

theorem degree {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) :
    ∀ᶠ a : ℕ in atTop, ∃ p d b q s : ℕ, Even p ∧ 2412*a ≤ p ∧
      0 < d ∧ 0 < b ∧ q.Prime ∧ 4*p*p^40 < q ∧ 0 < s ∧
      ∀ {B : Bounds} (S : Algorithm B) (C : ℕ),
        (∀ n k : ℕ, 0 < n → two (B.tau n k) ≤ ((C*n^a:ℕ):ℝ)) →
        (∀ n k : ℕ, 0 < n → B.ratio n k ≤ ratio a ν n) →
        integerRun p d b q S ∧ syndromeRun p d b (2^s) β S := by
  let ε := min 1 (ν/2)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨d,hd,ho⟩ := orders he
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp (ho.and (overhead_small hd he))
  filter_upwards [parameters hν hβ, eventually_ge_atTop p₀] with a ha hbig
  obtain ⟨p,hpar,ha,hp,hβp,hgap⟩ := ha
  have hp' : 2 ≤ p := by omega
  obtain ⟨⟨b,q,s,hs,hq,hprime,hupper,hfield,hμ,hsp,hfield',hupper',hμ'⟩,hh⟩ :=
    hp₀ p (by omega)
  have hb : 0 < b := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_pow hd.ne'] at hs
    have : 0 < p^4 := by positivity
    omega
  have enough (v μ : ℕ) (hv : 2 ≤ v) (hu : v ≤ p^44) (hm : (μ:ℝ) ≤ (p:ℝ)^(ε/2)) :
      overhead d v μ ≤ p ∧ 804*(p:ℝ)*overhead d v μ < (a:ℝ)^(1+ν) := by
    have h := hh v μ hv hu hm
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have h₁ := Real.rpow_le_rpow_of_exponent_le hp1 (show ε ≤ 1 from min_le_left ..)
    rw [Real.rpow_one] at h₁
    exact ⟨Nat.cast_le.mp (h.trans h₁),hgap _ (by unfold overhead loss; omega)
      (h.trans (Real.rpow_le_rpow_of_exponent_le hp1 (min_le_right ..)))⟩
  refine ⟨p,d,b,q,s,hpar,hp,hd,hb,hq,hprime,hsp,?_⟩
  intro B S C ht hr
  constructor
  · refine ⟨hq,?_⟩
    let : Fact q.Prime := ⟨hq⟩
    intro K _ _ T f
    obtain ⟨T⟩ := T
    obtain ⟨⟨E⟩,hl,hz⟩ := field_data T hq.two_le d
    have hk : 2*(d*b) ≤ Fintype.card K := by
      rw [T.order]
      exact le_trans (by omega : 2*(d*b) ≤ q) (Nat.le_self_pow (by decide) _)
    obtain ⟨hG,hg⟩ := enough q _ hq.two_le hupper hμ
    exact ⟨E,hp',hl,hk,integer_transfer T E (table K d q) S hp' hl hk hs hz ha hν
      ht hr f hprime hfield hp hG hg⟩
  · intro K _ _ T f
    obtain ⟨T⟩ := T
    have hq₂ : 2 ≤ 2^s := by omega
    obtain ⟨⟨E⟩,hl,hz⟩ := field_data T hq₂ d
    have hk : 2*(d*b) ≤ Fintype.card K := by
      rw [T.order]
      exact le_trans (by omega : 2*(d*b) ≤ 2^s) (Nat.le_self_pow (by decide) _)
    obtain ⟨hG,hg⟩ := enough (2^s) _ hq₂ hupper' hμ'
    exact ⟨E,hp',hl,hk,syndrome_transfer T E (table K d (2^s)) S hp' hl hk hs hz ha hν
      ht hr f hfield' hβp hG hg⟩

end DirectedSteiner.Fixed.Transfer
