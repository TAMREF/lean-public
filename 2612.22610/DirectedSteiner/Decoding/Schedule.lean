import DirectedSteiner.Decoding.Window
import DirectedSteiner.Fixed.Syndrome

/-! Enumerate every feasible pair and every balanced weight vector.
The enumeration and the padding use no solver estimates. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Decoding
open SAT Tradeoff Fixed.Syndrome

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def candidates (s : ℕ) :=
  ((range (s+1)) ×ˢ range (s+1)).filter fun i =>
    ∃ t : Pair s, fits t ∧ t.h = i.1 ∧ t.u = i.2

variable {s r : ℕ}

def select (i : candidates s) : Pair s := (mem_filter.mp i.property).2.choose

def partition (t : Pair s) := (balanced t.positive s).choose

def embed (_hr : r ≤ s) (x : Fin r → ZMod 2) (j : Fin s) : ZMod 2 :=
  if h : j.val < r then x ⟨j.val,h⟩ else 0

abbrev localChoices (t : Pair s) (w : Fin t.h → ℕ) (i : Fin t.h) :=
  ↥(choices (partition t) w i)

def vectors (hr : r ≤ s) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2)
    (t : Pair s) (w : Fin t.h → ℕ) (i : Fin t.h) (x : localChoices t w i) :=
  embed hr (entry Y b t.positive i x.val)

private theorem selected_pair (i : candidates s) :
    fits (select i) ∧ (select i).h = i.val.1 ∧ (select i).u = i.val.2 :=
  (mem_filter.mp i.property).2.choose_spec

private theorem same_pair (t u : Pair s) (hh : t.h = u.h) (hu : t.u = u.u) :
    t = u := by
  cases t
  cases u
  congr

private theorem padded {h : ℕ} (hr : r ≤ s) (x : Fin h → Fin r → ZMod 2) :
    (∑ i, embed hr (x i)) = 0 ↔ (∑ i, x i) = 0 := by
  constructor
  · intro he
    funext j
    have hj := congrFun he (Fin.castLE hr j)
    simpa only [Finset.sum_apply,embed,Fin.val_castLE,dite_eq_left j.isLt,Pi.zero_apply] using hj
  · intro he
    funext j
    by_cases hj : j.val < r
    · simpa only [Finset.sum_apply,embed,dite_eq_left hj,Pi.zero_apply] using congrFun he ⟨j.val,hj⟩
    · simp [Finset.sum_apply,embed,hj]

theorem listing (hs : 0 < s) (hz : bits s ≤ cutoff s) :
    (candidates s).card ≤ 2^(2*cutoff s) ∧
    (∀ i : candidates s, fits (select i)) ∧
    (∀ t : Pair s, fits t → ∃ i : candidates s, select i = t) := by
  refine ⟨?_,fun i => (selected_pair i).1,?_⟩
  · have h : s+1 ≤ 2^cutoff s := (show s+1 ≤ 4*s by omega).trans
      ((order_lower s).trans (Nat.pow_le_pow_right (by decide) hz))
    unfold candidates
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,two_mul,pow_add]
    exact Nat.mul_le_mul h h
  · intro t ht
    have hu : t.u ≤ s :=
      (Nat.le_mul_of_pos_left _ t.positive).trans
        ((Nat.le_mul_of_pos_right _ (show 0 < overhead s from
          (by decide : 0 < 256).trans_le (base_large hs))).trans
            (ht.2.1.trans (Nat.div_le_self _ _)))
    let i : candidates s := ⟨(t.h,t.u),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le t.size),mem_range.mpr (Nat.lt_succ_of_le hu)⟩,
      t,ht,rfl,rfl⟩⟩
    exact ⟨i,same_pair _ _ (selected_pair i).2.1 (selected_pair i).2.2⟩

theorem weights_bound (t : Pair s) (hf : fits t) (v : ℕ) :
    (weights (partition t) v).card ≤ 2^cutoff s ∧
    ∀ w i, Fintype.card (localChoices t w i) ≤ 2^(3*blocks s t.h) := by
  have hs := t.positive.trans_le t.size
  have hfull (i : Fin t.h) : (part (partition t) i).card ≤ s := by
    simpa only [Fintype.card_fin] using card_le_univ (part (partition t) i)
  constructor
  · apply (enumeration (partition t) v s hfull).1.trans
    have h : s+1 ≤ 2^bits s := (show s+1 ≤ 4*s by omega).trans (order_lower s)
    apply (Nat.pow_le_pow_left h t.h).trans
    rw [← pow_mul,mul_comm (bits s)]
    exact Nat.pow_le_pow_right (by decide) hf.2.2
  · intro w i
    have hparts : ∀ j, (part (partition t) j).card ≤ blocks s t.h :=
      (balanced t.positive s).choose_spec
    rw [Fintype.card_coe]
    exact ((enumeration (partition t) v _ hparts).2 w i).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem original (hr : r ≤ s) (v : ℕ) (Y : Fin s → Fin r → ZMod 2)
    (b : Fin r → ZMod 2) (t : Pair s) :
    (∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = b) ↔
    ∃ w : ↥(weights (partition t) v), ∃ x : History (localChoices t w.val),
      (∑ i, vectors hr Y b t w.val i (x i)) = 0 := by
  rw [decoding (partition t) t.positive v Y b]
  constructor
  · rintro ⟨w,hw,D,hD,he⟩
    refine ⟨⟨w,hw⟩,fun i => ⟨D i,hD i⟩,?_⟩
    exact (padded hr (fun i => entry Y b t.positive i (D i))).mpr he
  · rintro ⟨w,x,he⟩
    exact ⟨w.val,w.property,fun i => (x i).val,fun i => (x i).property,
      (padded hr (fun i => entry Y b t.positive i (x i).val)).mp he⟩

end DirectedSteiner.Decoding
