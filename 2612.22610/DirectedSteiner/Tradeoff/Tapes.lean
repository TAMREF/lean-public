import DirectedSteiner.SAT.Formula

/-! Finite random tapes for trials of different sizes. One good trial
suffices. The other trials may all fail, time out, or give invalid output. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff


open SAT

def Often {Ω : Type} [Fintype Ω] (p : Ω → Prop) :=
  2*Fintype.card Ω ≤ 3*(univ.filter p).card

theorem Often.mono {Ω : Type} [Fintype Ω] {p q : Ω → Prop} (hp : Often p)
    (h : ∀ w, p w → q w) : Often q :=
  hp.trans (Nat.mul_le_mul_left _ (card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ _,h w (mem_filter.mp hw).2⟩)))

structure Decision where
  Tape : Type
  finite : Fintype Tape
  nonempty : Nonempty Tape
  accept : Tape → Prop
  steps : Tape → ℕ

attribute [instance] Decision.finite Decision.nonempty

namespace Decision
variable {s : ℕ} {F : Formula s} {I : Type} [Fintype I] [DecidableEq I]

def Sound (R : Decision) (F : Formula s) := ∀ w, R.accept w → F.Sat
def Correct (R : Decision) (F : Formula s) := R.Sound F ∧ (F.Sat → Often R.accept)
def Deterministic (R : Decision) := Subsingleton R.Tape

theorem exact_on {R : Decision} (hc : R.Correct F) (hd : R.Deterministic)
    (w : R.Tape) : R.accept w ↔ F.Sat := by
  have : Subsingleton R.Tape := hd
  refine ⟨hc.1 w,fun hf => ?_⟩
  have hm := hc.2 hf
  have hp : 0 < (univ.filter R.accept).card := by
    have := Fintype.card_pos (α:=R.Tape)
    unfold Often at hm
    omega
  obtain ⟨u,hu⟩ := card_pos.mp hp
  exact Subsingleton.elim u w ▸ (mem_filter.mp hu).2

def search (F : Formula s) :=
  univ.filter (fun a : Formula.Assignment s => F.Satisfies a)

def enumerate (F : Formula s) : Decision where
  Tape := Unit
  finite := inferInstance
  nonempty := inferInstance
  accept _ := (search F).Nonempty
  steps _ := Fintype.card (Formula.Assignment s)*(3*s+1)

theorem enumeration (F : Formula s) : (enumerate F).Correct F := by
  have he : (search F).Nonempty ↔ F.Sat := by
    simp [search,filter_nonempty_iff,Formula.Sat]
  refine ⟨fun _ => he.mp,fun hs => ?_⟩
  change Often (fun _ : Unit => (search F).Nonempty)
  simp [Often,he.mpr hs]

def combine (R : I → Decision) : Decision where
  Tape := ∀ i, (R i).Tape
  finite := inferInstance
  nonempty := inferInstance
  accept w := ∃ i, (R i).accept (w i)
  steps w := ∑ i, (R i).steps (w i)

theorem deterministic {R : I → Decision} (hd : ∀ i, (R i).Deterministic) :
    (combine R).Deterministic :=
  ⟨fun u v => funext (fun i => (hd i).elim (u i) (v i))⟩

theorem combine_sound {R : I → Decision} (hs : ∀ i, (R i).Sound F) :
    (combine R).Sound F := by
  rintro w ⟨i,hi⟩
  exact hs i (w i) hi

theorem combine_correct {R : I → Decision} (hs : ∀ i, (R i).Sound F)
    {j : I} (hj : (R j).Correct F) : (combine R).Correct F := by
  refine ⟨combine_sound hs,fun hf => ?_⟩
  let A (i : I) := univ.filter fun w => i = j → (R i).accept w
  have ha : Fintype.piFinset A ⊆ univ.filter (fun w => (combine R).accept w) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,j,(mem_filter.mp (Fintype.mem_piFinset.mp hw j)).2 rfl⟩
  have he : ∏ i ∈ univ.erase j, (A i).card =
      ∏ i ∈ univ.erase j, Fintype.card (R i).Tape := by
    apply prod_congr rfl
    intro i hi
    simp [A,(mem_erase.mp hi).1]
  unfold Often
  refine le_trans ?_ (Nat.mul_le_mul_left 3 (card_le_card ha))
  change 2*Fintype.card (∀ i, (R i).Tape) ≤ 3*(Fintype.piFinset A).card
  rw [Fintype.card_piFinset,Fintype.card_pi,← mul_prod_erase _ (fun i => (A i).card)
    (mem_univ j),he,← mul_prod_erase _ (fun i => Fintype.card (R i).Tape)
    (mem_univ j),← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  have hu : A j = univ.filter (R j).accept := by simp [A]
  rw [hu]
  exact hj.2 hf

theorem combine_cost {R : I → Decision} {t : ℕ} (ht : ∀ i w, (R i).steps w ≤ t)
    (w : (combine R).Tape) : (combine R).steps w ≤ Fintype.card I * t := by
  apply (sum_le_sum (s:=univ) (g:=fun _ => t) (fun i _ => ht i (w i))).trans
  rw [sum_const,card_univ,smul_eq_mul]

end Decision
end DirectedSteiner.Tradeoff
