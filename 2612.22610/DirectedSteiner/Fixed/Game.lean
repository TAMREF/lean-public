import DirectedSteiner.Fixed.FalseWord
import DirectedSteiner.SAT.Laws
import DirectedSteiner.Approximation

/-! Section 13. Accept response tuples in the distance code whose sum is
zero. The prefix maps for the first false word depend on that word alone. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

abbrev Replies (p : ℕ) (K : Type) (m : ℕ) := Fin p → Vec K m

def error (w : ℕ) : ℝ := 1/(2:ℝ)^w

theorem mass_arithmetic {m L w : ℕ} (hw : w ≤ m) (hl : 0 < L) (F : ℕ) :
    ((2:ℝ)^(L*m)) * (F / 2^(6*(L*m))) = error (5*(L*m)) * F ∧
    error (5*(L*m)) ≤ error w := by
  unfold error
  refine ⟨?_,one_div_le_one_div_of_le (by positivity) ?_⟩
  · rw [show 6*(L*m) = L*m + 5*(L*m) by omega,pow_add]
    field_simp
  · apply pow_le_pow_right₀ (by norm_num)
    exact (hw.trans (Nat.le_mul_of_pos_left _ hl)).trans (Nat.le_mul_of_pos_left _ (by decide))

namespace Code

variable {K Z W : Type} [Field K] {p d b w m L : ℕ} {V : Fin p → Type}
    (A : Code K (d*b) w m) (X : ∀ i, V i → Symbol K d b w)
    (E : K ↪ Vec Bit L) [Fintype W] [DecidableEq W] (R : Reader (Index K d L) Z W)

def honest (v : History V) (c : Query K d w) : Replies p K m := fun i => A.answer c (X i (v i))

def accept (a : Replies p K m) := (∀ i, a i ∈ A.family (d*b+1)) ∧ (∑ i, a i) = 0

theorem pass (v : History V) (c : Query K d w) :
    A.accept (A.honest X v c) ↔ A.answer c (∑ i, X i (v i)) = 0 := by
  rw [accept,map_sum]
  exact ⟨fun h => h.2,fun h => ⟨fun _ => A.truthful ..,h⟩⟩

variable [Fintype K]

def game : Protocol V (Bundle m L Z) (Bundle m L W) (Query K d w) (Replies p K m) where
  codes i x := A.codes E R (X i x)
  answers _ := univ.filter A.accept
  read c a i := A.read E R c (a i)
  witness v := (∑ i, X i (v i)) = 0
  flag c a v := earliest (fun i => a i ≠ A.honest X v c i)

theorem local_error {v u : History V} {c : Query K d w} {i : Fin p} {a : Replies p K m}
    (hs : Protocol.Agrees v u i) (hf : (A.game X E R).flag c a v = some i) :
    (A.game X E R).flag c a u = some i := by
  obtain ⟨hi,hj⟩ := first_flag.mp hf
  apply first_flag.mpr
  have he (j : Fin p) (hj : j ≤ i) : A.honest X u c j = A.honest X v c j := by
    rw [honest,honest,hs j hj]
  exact ⟨by rw [he i le_rfl]; exact hi,fun j h => by rw [he j h.le]; exact hj j h⟩

theorem clear_card (v : History V) (c : Query K d w) :
    ((A.game X E R).clear v c).card = if c ∈ A.collisions (∑ i, X i (v i)) 0 then 1 else 0 := by
  have pass' : c ∈ A.collisions (∑ i, X i (v i)) 0 ↔ A.accept (A.honest X v c) := by
    rw [collisions,mem_filter,map_zero,A.pass,and_iff_right (mem_univ _)]
  have uniq {a} (ha : a ∈ (A.game X E R).clear v c) : a = A.honest X v c :=
    funext (fun i => not_not.mp (no_flag.mp (mem_filter.mp ha).2 i))
  split
  · rename_i ht
    have he : (A.game X E R).clear v c = {A.honest X v c} := by
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pass'.mp ht⟩,
        no_flag.mpr (fun _ he => he rfl)⟩,fun _ ha => uniq ha⟩
    rw [he,card_singleton]
  · rename_i ht
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain rfl := (uniq ha).symm
    exact ht (pass'.mpr (mem_filter.mp (mem_filter.mp ha).1).2)

theorem unflagged (hq : 2*(d*b) ≤ Fintype.card K)
    {v : History V} (hv : ¬ (A.game X E R).witness v) :
    (∑ c, (((A.game X E R).clear v c).card:ℝ)) ≤ Fintype.card (Query K d w) * error w := by
  have he : (∑ c, ((A.game X E R).clear v c).card) = (A.collisions (∑ i, X i (v i)) 0).card := by
    simp only [A.clear_card,← sum_filter]
    simp
  rw [← Nat.cast_sum,he]
  exact (A.few hq (x:=∑ i, X i (v i)) (y:=0) hv).2.1

theorem key_bound (v : History V) (c : Query K d w) (i : Fin p) :
    ((A.game X E R).keys v c i).card ≤ 2^(L*m) := by
  have hh (a) (ha : a ∈ (A.game X E R).bad v c i) (j : Fin p) (hj : j < i) :
      a j = A.honest X v c j :=
    not_not.mp ((first_flag.mp (mem_filter.mp ha).2).2 j hj)
  have hr : (univ : Finset (Vec K m)).card ≤ 2^(L*m) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (encodable E) _
  refine le_trans ?_ hr
  apply Protocol.key_count _ _ _ _ (fun a => a i) _ (fun _ _ => mem_univ _)
  intro a ha b' hb he
  apply Prod.ext
  · apply funext
    intro j
    change A.read E R c (a (j.castLE i.isLt.le)) = A.read E R c (b' (j.castLE i.isLt.le))
    rw [hh a ha _ j.isLt,hh b' hb _ j.isLt]
  · exact congrArg (A.read E R c) he

theorem flagged (hl : 0 < L) (v : History V) (c : Query K d w) (i : Fin p) :
    (A.game X E R).mass v c i ≤ error w * Fintype.card (Bundle m L W) := by
  let F := Fintype.card (Bundle m L W)
  have hx : (A.game X E R).mass v c i ≤
      ((A.game X E R).keys v c i).card * ((F:ℝ) / 2^(6*(L*m))) := by
    apply SAT.image_mass
    intro a ha
    have hd := (first_flag.mp (mem_filter.mp ha).2).1
    have ha' : A.accept a := (mem_filter.mp (mem_filter.mp ha).1).2
    have h := A.false_word E R (X i (v i)) c (ha'.1 i) hd
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h
  obtain ⟨he,hle⟩ := mass_arithmetic A.length hl F
  refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg F)))
  rw [← he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.key_bound X E R v c i) (by positivity)

theorem laws (hp : 0 < p) (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K) :
    (A.game X E R).Laws (error w) (error w) where
  stages := hp
  branching := (show 2 ≤ 2^m from Nat.le_self_pow (A.positive.trans_le A.length).ne' _).trans
    (outputs R hl)
  nonnegative₀ := by unfold error; positivity
  nonnegative₁ := by unfold error; positivity
  size i x := R.cardinal _ _
  truthful v hv c := ⟨A.honest X v c,
    mem_filter.mpr ⟨mem_univ _,(A.pass X v c).mpr (by rw [show (∑ i, X i (v i)) = 0 from hv,
      map_zero])⟩,fun _ => A.truth E R ..⟩
  local_flag _ _ _ _ _ _ ha := A.local_error X E R ha
  unflagged _ := A.unflagged X E R hq
  flagged := A.flagged X E R hl

include A R in
theorem terminal_floor (hp : 0 < p) (hl : 0 < L) :
    1 / (Fintype.card (Terminal p (Bundle m L W) (Query K d w)) : ℝ) ≤ error w := by
  have ho : 2^w ≤ Fintype.card (Bundle m L W) :=
    (Nat.pow_le_pow_right (by decide) A.length).trans (outputs R hl)
  apply one_div_le_one_div_of_le (by positivity)
  have ht := (ho.trans (Nat.le_self_pow hp.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Query K d w)))
  rw [Protocol.count_terminals]
  exact_mod_cast ht

end Code
end DirectedSteiner.Fixed
