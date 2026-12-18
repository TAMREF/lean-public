import DirectedSteiner.SAT.Laws
import DirectedSteiner.Fixed.Reader

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

abbrev Input (Z : Type) (D U L : ℕ) := Rep D U L → Z
abbrev Output (W : Type) (D U L : ℕ) := Rep D U L → W

variable {h d D U L : ℕ} {V : Fin h → Type} {K : Type} [Field K]
    (A : Family V K d D) (N : Nodes K D U) (E : K ≃ (Fin L → Bit))
    [Fintype K] {Z W : Type} [Fintype W] [DecidableEq W] (R : Fixed.Reader (Index K d L) Z W)

def game : Protocol V (Input Z D U L) (Output W D U L) (Test K d U) (Responses h K D U) where
  codes i x := R.allowed (4*L) (fun _ : Query D U L => word E (A.localPoly i x))
  answers _ := univ.filter N.Accept
  read c a i := R.query (4*L) (target N c) (claim N E (a i))
  witness v := A.total v = 0
  flag c a v := earliest fun i => a i ≠ A.honest N v c i

private theorem covered (v : History V) (c : Test K d U) :
    (game A N E R).Covers v c (A.honest N v c) := by
  intro i
  apply R.full
  intro j
  change word E (A.localPoly i (v i)) (target N c j) =
    claim N E (N.truth c (A.localPoly i (v i))) j
  rw [claim,N.truthful c (A.bound i (v i))]
  rfl

private theorem local_error {v w : History V} {c : Test K d U} {i : Fin h}
    {a : Responses h K D U}
    (hs : Protocol.Agrees v w i) (hf : (game A N E R).flag c a v = some i) :
    (game A N E R).flag c a w = some i := by
  obtain ⟨hi,hj⟩ := first_flag.mp hf
  apply first_flag.mpr
  have he (j : Fin h) (hj : j ≤ i) : A.honest N w c j = A.honest N v c j := by
    rw [Family.honest,Family.honest,hs j hj]
  exact ⟨by rw [he i le_rfl]; exact hi,fun j h => by rw [he j h.le]; exact hj j h⟩

private theorem clear_card (v : History V) (c : Test K d U) :
    ((game A N E R).clear v c).card = if c ∈ A.pass N v then 1 else 0 := by
  have uniq {a} (ha : a ∈ (game A N E R).clear v c) : a = A.honest N v c :=
    funext (fun i => not_not.mp (no_flag.mp (mem_filter.mp ha).2 i))
  split
  · rename_i ht
    have he : (game A N E R).clear v c = {A.honest N v c} := by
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

private theorem unflagged {v : History V} (hv : ¬ (game A N E R).witness v) :
    (∑ c, (((game A N E R).clear v c).card:ℝ)) ≤
      Fintype.card (Test K d U) * honestRate D (Fintype.card K) U := by
  have he : (∑ c, ((game A N E R).clear v c).card) = (A.pass N v).card := by
    simp only [clear_card,← sum_filter]
    simp
  rw [← Nat.cast_sum,he]
  exact (A.curve N (v:=v) hv).1

private theorem key_bound (v : History V) (c : Test K d U) (i : Fin h) :
    ((game A N E R).keys v c i).card ≤ Fintype.card K^(D*U) := by
  have hh (a) (ha : a ∈ (game A N E R).bad v c i) (j : Fin h) (hj : j < i) :
      a j = A.honest N v c j :=
    not_not.mp ((first_flag.mp (mem_filter.mp ha).2).2 j hj)
  have hr : (univ : Finset (Reply K D U)).card = Fintype.card K^(D*U) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [← hr]
  apply Protocol.key_count _ _ _ _ (fun a => a i) _ (fun _ _ => mem_univ _)
  intro a ha b hb he
  let f := fun r : Reply K D U => R.query (4*L) (target N c) (claim N E r)
  apply Prod.ext
  · apply funext
    intro j
    change f (a (j.castLE i.isLt.le)) = f (b (j.castLE i.isLt.le))
    rw [hh a ha _ j.isLt,hh b hb _ j.isLt]
  · exact congrArg f he

private theorem false_image (v : History V) (c : Test K d U) (i : Fin h)
    (a : Responses h K D U) (ha : a i ≠ A.honest N v c i) :
    (((game A N E R).codes i (v i)).image ((game A N E R).read c a i)).card *
      (Fintype.card K)^(4*(D*U)) ≤ Fintype.card (Output W D U L) := by
  have hl := R.limited (4*L) (fun _ : Query D U L => word E (A.localPoly i (v i)))
    (target N c) (claim N E (a i))
  apply le_trans _ hl
  apply Nat.mul_le_mul_left
  rw [field_size E,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc,mul_comm L]
  exact Nat.mul_le_mul_left _ (many_misses N E (A.bound i (v i)) c (a:=a i) ha).le

private theorem flagged (v : History V) (c : Test K d U) (i : Fin h) :
    (game A N E R).mass v c i ≤ falseRate D (Fintype.card K) U * Fintype.card (Output W D U L) := by
  let Y := Fintype.card (Output W D U L)
  let Q := Fintype.card K
  have hq : 0 < Q := Fintype.card_pos
  have hx : (game A N E R).mass v c i ≤
      ((game A N E R).keys v c i).card * ((Y:ℝ)/(Q:ℝ)^(4*(D*U))) := by
    apply image_mass
    intro a ha
    have hd := (first_flag.mp (mem_filter.mp ha).2).1
    exact cast_limit (false_image A N E R v c i a hd) hq
  refine hx.trans ?_
  rw [← combine_errors (Q:=Q) hq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast key_bound A N E R v c i

theorem short_laws (hh : 0 < h) (hl : 0 < L) :
    (game A N E R).Laws (honestRate D (Fintype.card K) U) (falseRate D (Fintype.card K) U) := by
  refine ⟨hh,?_,by unfold honestRate; positivity,by unfold falseRate; positivity,
    fun i x => R.cardinal _ _,?_,fun _ _ _ _ _ _ ha => local_error A N E R ha,
    fun _ => unflagged A N E R,flagged A N E R⟩
  · have hr : 0 < Fintype.card (Rep D U L) := by
      have hd := N.pos
      have hu := N.samples
      simp only [Rep,Query,Visit,Fintype.card_prod,Fintype.card_fin]
      positivity
    rw [Fintype.card_fun]
    exact R.branching.trans (Nat.le_self_pow hr.ne' _)
  · intro v hv c
    exact ⟨A.honest N v c,mem_filter.mpr ⟨mem_univ _,A.completeness N hv c⟩,
      covered A N E R v c⟩

end DirectedSteiner.SAT.Short
