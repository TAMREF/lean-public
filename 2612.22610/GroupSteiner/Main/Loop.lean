import GroupSteiner.Main.Fuel
import GroupSteiner.CompressedTour.Network

/-! A budget trial either rejects or returns a union of covering edge sets.
The counter includes the final, unsuccessful search when a guess fails. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Greedy

structure Trial (E : Type) where
  answer : Option (Finset E)
  calls : ℕ

variable {V E G : Type} [DecidableEq G]
    (f : ℕ) (report : Finset G → Finset G) (edges : Finset G → Finset E)

def run : ℕ → Finset G → Trial E
  | 0, a => ⟨if a = ∅ then some ∅ else none,0⟩
  | n+1, a =>
    if a = ∅ then ⟨some ∅,0⟩
    else if a.card ≤ f*(report a).card then
      let r := run n (a \ report a)
      ⟨r.answer.map (fun S => edges a ∪ S),r.calls+1⟩
    else ⟨none,1⟩

theorem count (n : ℕ) (a : Finset G) : (run f report edges n a).calls ≤ n := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.succ_le_succ (Nat.zero_le _)

variable {f report edges} {N : Network V E G} {B : ℕ}

theorem sound (ok : ∀ a, N.Covers (edges a) (report a) ∧ N.bill (edges a) ≤ B)
    (f n : ℕ) (a : Finset G) {S : Finset E} (hs : (run f report edges n a).answer = some S) :
    N.Covers S a ∧ N.bill S ≤ n*B := by
  have empty (n : ℕ) : N.Covers ∅ ∅ ∧ N.bill ∅ ≤ n*B := by
    simp [Network.Covers,Network.bill]
  induction n generalizing S a with
  | zero =>
    rw [run] at hs
    by_cases ha : a = ∅
    · subst a
      simp only [ite_true,Option.some.injEq] at hs
      subst S; exact empty _
    · simp [ha] at hs
  | succ n ih =>
    rw [run] at hs
    split at hs
    · rename_i ha
      subst a
      cases hs; exact empty _
    split at hs
    · obtain ⟨T,ht,rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨hc,hb⟩ := ih _ ht
      have hsub : a ⊆ report a ∪ a \ report a := by
        intro i hi
        by_cases hh : i ∈ report a
        · exact mem_union_left _ hh
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hh⟩)
      refine ⟨((ok a).1.union hc).mono Subset.rfl hsub,?_⟩
      rw [Nat.succ_mul,add_comm]
      exact (N.bill_union _ _).trans (Nat.add_le_add (ok a).2 hb)
    · cases hs

theorem succeeds (hf : 0 < f)
    (ok : ∀ a, report a ⊆ a ∧ a.card ≤ f*(report a).card)
    (edges : Finset G → Finset E) {n : ℕ} {a : Finset G} (h : Enough f n a.card) :
    ∃ S, (run f report edges n a).answer = some S := by
  induction n generalizing a with
  | zero =>
    rw [run,ite_eq_left (card_eq_zero.mp (finish hf h))]
    exact ⟨_,rfl⟩
  | succ n ih =>
    rw [run]
    by_cases ha : a = ∅
    · rw [ite_eq_left ha]; exact ⟨_,rfl⟩
    rw [ite_eq_right ha,ite_eq_left (ok a).2]
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp ha)
    have hh := card_sdiff_of_subset (ok a).1
    have hs := card_le_card (ok a).1
    have hstep : f*(a \ report a).card + a.card ≤ f*a.card := by
      have he : (a \ report a).card + (report a).card = a.card := by omega
      have hm := congrArg (f * ·) he
      rw [mul_add] at hm
      exact (Nat.add_le_add_left (ok a).2 _).trans_eq hm
    obtain ⟨T,ht⟩ := ih (consume hf hp h (by omega) hstep)
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨T,ht,rfl⟩⟩

end GroupSteiner.Greedy
