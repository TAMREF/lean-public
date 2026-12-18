import DirectedSteiner.SAT.Queries
import DirectedSteiner.FirstFlag

/-! Counting distinct public prefixes. Only the polynomial at the first
false stage needs to be specified, regardless of the possible suffixes. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


def honestRate (D Q U : ℕ) : ℝ := (D/(Q:ℝ))^U
def falseRate (D Q U : ℕ) : ℝ := 1/(Q:ℝ)^(3*(D*U))

theorem field_size {K : Type} [Fintype K] {L : ℕ} (E : K ≃ (Fin L → Bit)) :
    Fintype.card K = 2^L := by
  rw [Fintype.card_congr E,Fintype.card_fun,Fintype.card_fin,ZMod.card]

namespace Family
variable {h d D U L : ℕ} {V : Fin h → Type} {K : Type} [Field K]
    (A : Family V K d D) (N : Nodes K D U) (E : K ≃ (Fin L → Bit))
variable [Fintype K] {T : Type} [Fintype T] [DecidableEq T]
    (m : Encoding.Matching (Fintype.card (Index K d L)) T)

def game : Protocol V (Input T D U L) (Output T D U L) (Test K d U) (Responses h K D U) where
  codes i x := allowed E m D U (A.localPoly i x)
  answers _ := univ.filter N.Accept
  read c a i := SAT.read N E m c (a i)
  witness v := A.total v = 0
  flag c a v := earliest fun i => a i ≠ A.honest N v c i

theorem covers (v : History V) (c : Test K d U) :
    (A.game N E m).Covers v c (A.honest N v c) :=
  fun i => true_map N E m (A.bound i (v i)) c

theorem local_error {v w : History V} {c : Test K d U} {i : Fin h} {a : Responses h K D U}
    (hs : Protocol.Agrees v w i) (hf : (A.game N E m).flag c a v = some i) :
    (A.game N E m).flag c a w = some i := by
  obtain ⟨hi,hj⟩ := first_flag.mp hf
  apply first_flag.mpr
  have he (j : Fin h) (hj : j ≤ i) : A.honest N w c j = A.honest N v c j := by
    rw [honest,honest,hs j hj]
  exact ⟨by rw [he i le_rfl]; exact hi,fun j h => by rw [he j h.le]; exact hj j h⟩

theorem clear_card (v : History V) (c : Test K d U) :
    ((A.game N E m).clear v c).card = if c ∈ A.pass N v then 1 else 0 := by
  have uniq {a} (ha : a ∈ (A.game N E m).clear v c) : a = A.honest N v c :=
    funext (fun i => not_not.mp (no_flag.mp (mem_filter.mp ha).2 i))
  split
  · rename_i ht
    have he : (A.game N E m).clear v c = {A.honest N v c} := by
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩,
        no_flag.mpr (fun _ he => he rfl)⟩,fun _ ha => uniq ha⟩
    rw [he,card_singleton]
  · rename_i ht
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain rfl := (uniq ha).symm
    exact ht (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp ha).1).2⟩)

theorem unflagged {v : History V} (hv : ¬ (A.game N E m).witness v) :
    (∑ c, (((A.game N E m).clear v c).card:ℝ)) ≤
      Fintype.card (Test K d U) * honestRate D (Fintype.card K) U := by
  have he : (∑ c, ((A.game N E m).clear v c).card) = (A.pass N v).card := by
    simp only [A.clear_card,← sum_filter]
    simp
  rw [← Nat.cast_sum,he]
  exact (A.curve N (v:=v) hv).1

theorem key_bound (v : History V) (c : Test K d U) (i : Fin h) :
    ((A.game N E m).keys v c i).card ≤ Fintype.card K^(D*U) := by
  have hh (a) (ha : a ∈ (A.game N E m).bad v c i) (j : Fin h) (hj : j < i) :
      a j = A.honest N v c j :=
    not_not.mp ((first_flag.mp (mem_filter.mp ha).2).2 j hj)
  have hr : (univ : Finset (Reply K D U)).card = Fintype.card K^(D*U) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [← hr]
  apply Protocol.key_count _ _ _ _ (fun a => a i) _ (fun _ _ => mem_univ _)
  intro a ha b hb he
  apply Prod.ext
  · apply funext
    intro j
    change SAT.read N E m c (a (j.castLE i.isLt.le)) =
      SAT.read N E m c (b (j.castLE i.isLt.le))
    rw [hh a ha _ j.isLt,hh b hb _ j.isLt]
  · exact congrArg (SAT.read N E m c) he

end Family
end DirectedSteiner.SAT
