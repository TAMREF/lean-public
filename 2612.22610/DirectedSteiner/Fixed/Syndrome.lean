import DirectedSteiner.Fixed.Graph

/-! Section 13. Partition the columns of a binary matrix, enumerate
local weights and retain the actual subsets as list indices. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Syndrome

variable {p s r : ℕ}

def part (g : Fin s → Fin p) (i : Fin p) := univ.filter fun j => g j = i

def weights (g : Fin s → Fin p) (v : ℕ) :=
  (Fintype.piFinset fun i => range ((part g i).card + 1)).filter fun w => ∑ i, w i ≤ v

def choices (g : Fin s → Fin p) (w : Fin p → ℕ) (i : Fin p) :=
  (part g i).powersetCard (w i)

def entry (A : Fin s → Vec (ZMod 2) r) (t : Vec (ZMod 2) r) (hp : 0 < p)
    (i : Fin p) (D : Finset (Fin s)) :=
  (∑ j ∈ D, A j) + if i = ⟨0,hp⟩ then t else 0

theorem balanced (hp : 0 < p) (s : ℕ) :
    ∃ g : Fin s → Fin p, ∀ i, (part g i).card ≤ (s + p - 1) / p := by
  let k := (s+p-1)/p
  have h : s ≤ p*k := by
    have := Nat.mod_add_div (s+p-1) p
    have := Nat.mod_lt (s+p-1) hp
    unfold k
    omega
  let e : Fin s ↪ Fin p × Fin k :=
    (Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_prod,Fintype.card_fin] using h)).some
  refine ⟨fun j => (e j).1,fun i => ?_⟩
  have hk : (univ : Finset (Fin k)).card = k := by simp
  refine le_trans ?_ hk.le
  apply card_le_card_of_injOn (fun j => (e j).2) (fun _ _ => mem_univ _)
  intro j hj l hl he
  exact e.injective (Prod.ext ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm) he)

theorem enumeration (g : Fin s → Fin p) (v k : ℕ) (hk : ∀ i, (part g i).card ≤ k) :
    (weights g v).card ≤ (k+1)^p ∧ ∀ w i, (choices g w i).card ≤ 2^k := by
  constructor
  · unfold weights
    apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : Fin p, (k+1) := prod_le_prod fun i _ => by
        rw [card_range]
        exact Nat.succ_le_succ (hk i)
      _ = _ := by simp
  · intro w i
    calc
      _ ≤ (part g i).powerset.card :=
        card_le_card fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
      _ = 2^(part g i).card := card_powerset _
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (hk i)

theorem decoding (g : Fin s → Fin p) (hp : 0 < p) (v : ℕ)
    (A : Fin s → Vec (ZMod 2) r) (t : Vec (ZMod 2) r) :
    (∃ D : Finset (Fin s), D.card ≤ v ∧ (∑ j ∈ D, A j) = t) ↔
      ∃ w ∈ weights g v, ∃ D : Fin p → Finset (Fin s),
        (∀ i, D i ∈ choices g w i) ∧ (∑ i, entry A t hp i (D i)) = 0 := by
  have ht : -t = t := funext fun j => ZMod.neg_eq_self_mod_two (t j)
  have test (D : Fin p → Finset (Fin s)) :
      (∑ i, entry A t hp i (D i)) = 0 ↔ (∑ i, ∑ j ∈ D i, A j) = t := by
    simp only [entry,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,add_eq_zero_iff_eq_neg,ht]
  constructor
  · rintro ⟨D,hv,hs⟩
    let B (i : Fin p) := D.filter fun j => g j = i
    have sub (i : Fin p) : B i ⊆ part g i :=
      fun j hj => mem_filter.mpr ⟨mem_univ j,(mem_filter.mp hj).2⟩
    have hc : D.card = ∑ i, (B i).card :=
      card_eq_sum_card_fiberwise (f:=g) (fun _ _ => mem_univ _)
    refine ⟨fun i => (B i).card,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hc.symm.trans_le hv⟩,
      B,fun i => mem_powersetCard.mpr ⟨sub i,rfl⟩,(test B).mpr ((sum_fiberwise D g A).trans hs)⟩
    exact fun i => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (sub i)))
  · rintro ⟨w,hw,D,hd,hs⟩
    have hpart (i : Fin p) : D i ⊆ part g i ∧ (D i).card = w i :=
      mem_powersetCard.mp (hd i)
    have hdis : (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint D := by
      intro i _ l _ hil
      apply disjoint_left.mpr
      intro j hj hlj
      have hi : g j = i := (mem_filter.mp ((hpart i).1 hj)).2
      have hl : g j = l := (mem_filter.mp ((hpart l).1 hlj)).2
      exact hil (hi.symm.trans hl)
    refine ⟨univ.biUnion D,?_,(sum_biUnion hdis).trans ((test D).mp hs)⟩
    rw [card_biUnion hdis,sum_congr rfl (fun i _ => (hpart i).2)]
    exact (mem_filter.mp hw).2

end DirectedSteiner.Fixed.Syndrome
