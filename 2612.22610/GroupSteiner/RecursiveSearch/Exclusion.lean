import GroupSteiner.RecursiveSearch.DAG

/-!
An online proof of (10). P i includes the answer currently being written,
r i is the number of its unpaid ticks, and B i is the union of the sets
excluded at earlier requests of *original* record i. The second inequality
also compares B j to the prefix of a different record i. This permits a
copy in the middle of an answer, even with different donor and recipient
gains rounding to the same duration.
-/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {G α ι : Type*} [DecidableEq G] {t R U : ℕ}
    {W : ι → Word α t} {P B : ι → Finset G} {r D : ι → ℕ}

theorem cost_append_different {w v : Word α t} (h : w ≠ v) (a b : α) :
    changeCost w v + 1 ≤ changeCost (appendLetter w a) (appendLetter v b) := by
  let s := lcp (appendLetter w a) (appendLetter v b)
  have hp : pref s (appendLetter w a) = pref s (appendLetter v b) := (lcp_spec _ _).2
  have hs : s ≤ t := by
    by_contra! hm
    apply h
    apply (pref_full_iff w v).mp
    have hh := pref_mono (show t ≤ s by omega) hp
    rwa [pref_append le_rfl, pref_append le_rfl] at hh
  rw [pref_append hs,pref_append hs] at hp
  have hh := (le_lcp hs).mpr hp
  change t - lcp w v + 1 ≤ t + 1 - s
  omega

theorem cost_append_le (w v : Word α t) (a b : α) :
    changeCost w v ≤ changeCost (appendLetter w a) (appendLetter v b) := by
  by_cases he : w = v
  · simp [he]
  · exact (Nat.le_succ _).trans (cost_append_different he _ _)

theorem cost_symm (w v : Word α t) : changeCost w v = changeCost v w := by
  have he : agreements w v = agreements v w := by
    ext i
    simp only [agreements,mem_filter,eq_comm]
  have hh : lcp w v = lcp v w := by simp [lcp,he]
  rw [changeCost,changeCost,hh]

structure Exclusion (R U : ℕ) (W : ι → Word α t) (P B : ι → Finset G)
    (r D : ι → ℕ) : Prop where
  pair : ∀ i j, R * (P i \ P j).card ≤ U * (changeCost (W i) (W j) + r i)
  ever : ∀ i j, R * (B j ∪ P i).card ≤ U * (t + D j + changeCost (W i) (W j) + r i)

namespace Exclusion

theorem start (R U : ℕ) (W : ι → Word α 0) :
    Exclusion R U W (fun _ => (∅:Finset G)) (fun _ => ∅) (fun _ => 0) (fun _ => 0) := by
  constructor <;> intros <;> simp

theorem append (H : Exclusion R U W P B r D)
    (same : ∀ i j, W i = W j → P i = P j) (Z : ι → α) :
    Exclusion R U (fun i => appendLetter (W i) (Z i)) P B (fun i => r i - 1) D := by
  constructor
  · intro i j
    by_cases he : W i = W j
    · simp [same i j he]
    have hh := cost_append_different he (Z i) (Z j)
    exact (H.pair i j).trans (Nat.mul_le_mul_left _ (by omega))
  · intro i j
    have hh := cost_append_le (W i) (W j) (Z i) (Z j)
    exact (H.ever i j).trans (Nat.mul_le_mul_left _ (by omega))

theorem copy (H : Exclusion R U W P B r D) (V : ι → Word α t) (k : ι → ι)
    (cost : ι → ℕ) (old : ∀ i, W (k i) = V i)
    (same : ∀ i, r (k i) = r i)
    (paid : ∀ i, changeCost (W i) (V i) ≤ cost i) :
    Exclusion R U V (fun i => P (k i)) B r (fun j => D j + cost j) := by
  constructor
  · intro i j
    simpa only [old,same] using H.pair (k i) (k j)
  · intro i j
    have h := H.ever (k i) j
    rw [old,same] at h
    have hc := cost_triangle (V i) (V j) (W j)
    rw [cost_symm (V j) (W j)] at hc
    have hj := paid j
    exact h.trans (Nat.mul_le_mul_left _ (by omega))

/-- A new wait-end logs the entire current prefix, including groups that
were already excluded at an earlier request. -/
theorem log (H : Exclusion R U W P B r D) (B' : ι → Finset G)
    (add : ∀ j, B' j = B j ∨ (B' j = B j ∪ P j ∧ r j = 0)) :
    Exclusion R U W P B' r D := by
  refine ⟨H.pair,?_⟩
  intro i j
  rcases add j with he|⟨he,hz⟩
  · rw [he]; exact H.ever _ _
  rw [he]
  have heq : B j ∪ P j ∪ P i = B j ∪ P j ∪ (P i \ P j) := by
    ext g
    simp only [mem_union,mem_sdiff]
    tauto
  rw [heq]
  have hever := H.ever j j
  rw [cost_self,hz,add_zero,add_zero] at hever
  have hb := Nat.mul_le_mul_left R (card_union_le (B j ∪ P j) (P i \ P j))
  linarith only [hb,hever,H.pair i j]

theorem gain (H : Exclusion R U W P B r D) (A : ι → Finset G) (v : ι → ℕ)
    (pay : ∀ i, R * (A i).card ≤ U * v i) :
    Exclusion R U W (fun i => P i ∪ A i) B (fun i => r i + v i) D := by
  constructor
  · intro i j
    have hs : (P i ∪ A i) \ (P j ∪ A j) ⊆ (P i \ P j) ∪ A i := by
      intro g
      simp only [mem_sdiff,mem_union]
      tauto
    have hh := Nat.mul_le_mul_left R ((card_le_card hs).trans (card_union_le _ _))
    linarith only [hh,H.pair i j,pay i]
  · intro i j
    rw [← union_assoc]
    have hh := Nat.mul_le_mul_left R (card_union_le (B j ∪ P i) (A i))
    linarith only [hh,H.ever i j,pay i]

theorem finish (H : Exclusion R U W P B r D) (j : ι) (hj : r j = 0) :
    R * (B j).card ≤ U * (t + D j) := by
  have he := H.ever j j
  rw [cost_self,hj,add_zero,add_zero] at he
  exact (Nat.mul_le_mul_left _ (card_le_card subset_union_left)).trans he

end Exclusion
end GroupSteiner.Search
